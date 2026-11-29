import research.A305709Farey

/-!
# Explicit square-product certificates at the remaining Pell boundaries

Each table entry supplies either a small multiplier q or a fixed linear change
of the Pell pair. The checker computes two integers, verifies the strict bounds
and proves their product with 2a² is square. The only two skipped parameters
are a=2 and a=14 (n=8 and n=392).
-/
namespace A305709Bounded
open A305709Pell

inductive Certificate
  | fixed (q : Nat)
  | rotate (m : Nat) (k : Int)

private def edge (u v : Nat) := min (u*u) (2*v*v)+u*v

-- Bounded Newton iteration only proposes integers. The strict inequalities
-- below independently validate each result, so correctness needs no bound
-- on Newton convergence or any correctness claim about the search.
private def newton (n : Nat) : Nat → Nat → Nat
  | 0,g => g
  | k+1,g => let next := (g+n/g)/2; if next<g then newton n k next else g

private def guess (n : Nat) := newton n 20 (1 <<< (n.log2/2+1))

private def triple (c : Certificate) (u v : Nat) : Nat × Nat × Nat :=
  let a := edge u v
  match c with
  | .fixed q => (q,guess (2*a^2/q)+1,guess (a^2/q)+1)
  | .rotate m k =>
    let U := ((m:Int)*u+2*k*v).natAbs
    let V := ((m:Int)*v+k*u).natAbs
    (2*a^2/min (U^2) (2*V^2)+1,U,V)

private def check (c : Certificate) (u v : Nat) : Bool :=
  let (q,U,V) := triple c u v
  let a := edge u v
  decide (2*a^2 < q*min (U^2) (2*V^2) ∧ min (U^2) (2*V^2) < max (U^2) (2*V^2) ∧
    q*max (U^2) (2*V^2) < 2*(a+1)^2 ∧ 0<q)

private theorem valid {u v : Nat} {c : Certificate} (h : check c u v = true) :
    Good 2 (edge u v) := by
  obtain ⟨q,U,V,eq⟩ : ∃ q U V, triple c u v=(q,U,V) := ⟨_,_,_,rfl⟩
  simp only [check,eq,decide_eq_true_eq] at h
  obtain ⟨left,neq,right,pq⟩ := h
  let a := edge u v
  let x := q*min (U^2) (2*V^2)
  let y := q*max (U^2) (2*V^2)
  have xy : x<y := Nat.mul_lt_mul_of_pos_left neq pq
  have prod : 2*a^2*x*y=(2*a*q*U*V)^2 := by
    dsimp [x,y]
    by_cases order : U^2 ≤ 2*V^2
    · rw [Nat.min_eq_left order,Nat.max_eq_right order];grind
    · rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)];grind
  refine ⟨(x:Int),(y:Int),((2*a*q*U*V:Nat):Int),?_,Int.ofNat_lt.mpr xy,?_,?_⟩
  · have hl := Int.ofNat_lt.mpr left
    simpa [x,Int.natCast_mul,Int.natCast_pow] using hl
  · have hr := Int.ofNat_lt.mpr right
    simpa [y,Int.natCast_mul,Int.natCast_pow] using hr
  · have cast := congrArg (fun m : Nat => (m:Int)) prod
    simpa [a,Int.natCast_pow,Int.natCast_mul] using cast

private def replay : List Certificate → Nat → Nat → Bool
  | [],_,_ => true
  | c::rest,u,v => check c u v && replay rest (u+2*v) (u+v)

private theorem agree {j u v : Nat} (h : pell j=((u:Int),(v:Int))) :
    boundary j=(edge u v:Int) := by
  unfold boundary;rw [h]
  change min ((u:Int)*u) (2*v*v) + u*v = _
  by_cases lt : u*u≤2*v*v
  · have le : (u:Int)*u≤2*v*v := by
      have := Int.ofNat_le.mpr lt
      simpa [Int.natCast_mul] using this
    simp only [Int.min_eq_left le,edge,Nat.min_eq_left lt,Int.natCast_add,Int.natCast_mul]
  · have le : (2:Int)*v*v≤u*u := by
      have := Int.ofNat_le.mpr (show 2*v*v≤u*u by omega)
      simpa [Int.natCast_mul] using this
    simp [Int.min_eq_right le,edge,Nat.min_eq_right (show 2*v*v≤u*u by omega),Int.natCast_mul]

private theorem nextPair {j u v : Nat} (h : pell j=((u:Int),(v:Int))) :
    pell (j+1)=(((u+2*v:Nat):Int),((u+v:Nat):Int)) := by
  simp [pell,h,Int.natCast_add,Int.natCast_mul]

private def after : Nat → Nat → Nat → Nat × Nat
  | 0,u,v => (u,v)
  | j+1,u,v => after j (u+2*v) (u+v)

/-- A prefix records coverage at every Pell boundary from index two onward. -/
private def Prefix (j u v : Nat) :=
  pell j=((u:Int),(v:Int)) ∧ ∀ k : Nat, 2≤k → k<j → Good 2 (boundary k)

private theorem extend (cs : List Certificate) {j u v U V : Nat} (prev : Prefix j u v)
    (ok : replay cs u v=true) (endpoints : after cs.length u v=(U,V)) : Prefix (j+cs.length) U V := by
  induction cs generalizing j u v with
  | nil =>
    change (u,v)=(U,V) at endpoints
    cases endpoints
    exact prev
  | cons c cs ih =>
    have both := Bool.and_eq_true_iff.mp ok
    have succ : Prefix (j+1) (u+2*v) (u+v) := by
      refine ⟨nextPair prev.1,?_⟩
      intro k two lt
      by_cases earlier : k<j
      · exact prev.2 _ two earlier
      · have eq : k=j := by omega
        rw [eq,agree prev.1]
        exact valid both.1
    have e := ih succ both.2 endpoints
    have same : j+(c::cs).length=(j+1)+cs.length := by simp;omega
    rw [same];exact e

private theorem start : Prefix 2 7 5 := ⟨by decide, by intro k two lt;omega⟩

private def block2 : List Certificate := [
  .fixed 3, .fixed 7, .fixed 3, .fixed 5, .fixed 3, .fixed 3, .fixed 7, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto10 : Prefix 10 8119 5741 :=
  extend block2 start (by decide) (by decide)

private def block10 : List Certificate := [
  .fixed 3, .rotate 3 (1), .fixed 3, .fixed 13, .fixed 3, .fixed 23, .fixed 23, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto18 : Prefix 18 9369319 6625109 :=
  extend block10 upto10 (by decide) (by decide)

private def block18 : List Certificate := [
  .fixed 11, .fixed 23, .fixed 5, .fixed 15, .fixed 11, .fixed 55, .rotate 1 (3), .rotate 2 (3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto26 : Prefix 26 10812186007 7645370045 :=
  extend block18 upto18 (by decide) (by decide)

private def block26 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 113, .rotate 1 (2), .fixed 5, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto34 : Prefix 34 12477253282759 8822750406821 :=
  extend block26 upto26 (by decide) (by decide)

private def block34 : List Certificate := [
  .fixed 7, .fixed 7, .fixed 7, .fixed 5, .fixed 5, .fixed 13, .fixed 11, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto42 : Prefix 42 14398739476117879 10181446324101389 :=
  extend block34 upto34 (by decide) (by decide)

private def block42 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto50 : Prefix 50 16616132878186749607 11749380235262596085 :=
  extend block42 upto42 (by decide) (by decide)

private def block50 : List Certificate := [
  .fixed 3, .fixed 11, .fixed 11, .fixed 11, .fixed 13, .fixed 3, .fixed 7, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto58 : Prefix 58 19175002942688032928599 13558774610046711780701 :=
  extend block50 upto50 (by decide) (by decide)

private def block58 : List Certificate := [
  .fixed 3, .fixed 5, .fixed 5, .rotate 1 (2), .rotate 1 (2), .fixed 3, .fixed 11, .fixed 11]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto66 : Prefix 66 22127936779729111812853639 15646814150613670132332869 :=
  extend block58 upto58 (by decide) (by decide)

private def block66 : List Certificate := [
  .fixed 5, .fixed 3, .fixed 11, .rotate 1 (2), .fixed 5, .fixed 3, .fixed 13, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto74 : Prefix 74 25535619868804452344000170807 18056409971033565286000350125 :=
  extend block66 upto66 (by decide) (by decide)

private def block74 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .rotate 1 (2), .rotate 3 (5), .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto82 : Prefix 82 29468083200663558275864384257639 20837081459758583726374271711381 :=
  extend block74 upto74 (by decide) (by decide)

private def block82 : List Certificate := [
  .fixed 17, .rotate 1 (2), .fixed 37, .fixed 17, .fixed 5, .fixed 5, .fixed 13, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto90 : Prefix 90 34006142477945877445895155433144599 24045973948151434586670623554583549 :=
  extend block82 upto82 (by decide) (by decide)

private def block90 : List Certificate := [
  .fixed 13, .fixed 21, .fixed 21, .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto98 : Prefix 98 39243058951466341909004733505464609607 27749033099085295754434173207717704165 :=
  extend block90 upto90 (by decide) (by decide)

private def block98 : List Certificate := [
  .fixed 3, .fixed 5, .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 11, .fixed 19]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto106 : Prefix 106 45286456023849680617114016570150726341879 32022360150370483149182449211082676022861 :=
  extend block98 upto98 (by decide) (by decide)

private def block106 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 7, .fixed 5, .fixed 3, .fixed 19, .fixed 15, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto114 : Prefix 114 52260531008463579965807666117220432733918759 36953775864494438468860791955416200412677429 :=
  extend block106 upto106 (by decide) (by decide)

private def block114 : List Certificate := [
  .fixed 3, .fixed 5, .fixed 3, .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto122 : Prefix 122 60308607497310947430861429585255809224215906007 42644625325266431622582204734101084193553730205 :=
  extend block114 upto114 (by decide) (by decide)

private def block122 : List Certificate := [
  .fixed 5, .fixed 3, .fixed 3, .fixed 19, .rotate 1 (4), .fixed 3, .fixed 5, .rotate 1 (6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto130 : Prefix 130 69596080791365824871634123933719086624312421613319 49211860671581597598021395402360695743160591979141 :=
  extend block122 upto122 (by decide) (by decide)

private def block130 : List Certificate := [
  .fixed 3, .fixed 3, .rotate 1 (2), .rotate 1 (2), .fixed 5, .rotate 1 (2), .fixed 3, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto138 : Prefix 138 80313816924628664590918348158082240708647310325864119 56790444570379838361685067712119508786523129590198509 :=
  extend block130 upto130 (by decide) (by decide)

private def block138 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 33, .fixed 19, .fixed 13, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto146 : Prefix 146 92682075134940687572094902140302972058692371803625580007 65536123822357661887786970118390510778951948386497100245 :=
  extend block138 upto138 (by decide) (by decide)

private def block146 : List Certificate := [
  .fixed 3, .rotate 11 (7), .rotate 1 (4), .fixed 11, .fixed 5, .fixed 23, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto154 : Prefix 154 106955034391904628829532926151561471673490288414073593463959 75628630100556171438667801831554937319401761914888063484221 :=
  extend block146 upto146 (by decide) (by decide)

private def block154 : List Certificate := [
  .fixed 3, .fixed 5, .fixed 5, .fixed 3, .rotate 2 (3), .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto162 : Prefix 162 123426017006182806728593424683999798008235734137469123231828679 87275373599917999482560755526644279276078854297832438763690789 :=
  extend block154 upto154 (by decide) (by decide)

private def block162 : List Certificate := [
  .rotate 5 (3), .rotate 1 (4), .fixed 13, .fixed 5, .fixed 3, .rotate 1 (2), .fixed 7, .rotate 1 (5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto170 : Prefix 170 142433516670100567060167982552409615340032363704350954135936831607 100715705505675270846703673209945666729657678457936719445235686285 :=
  extend block162 upto162 (by decide) (by decide)

private def block170 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 15, .fixed 3, .fixed 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto178 : Prefix 178 164368154811279048204627123272056012102599339479086863603747871845799 116225836878175662639096556323521772761745684861604676407363218282101 :=
  extend block170 upto170 (by decide) (by decide)

private def block178 : List Certificate := [
  .fixed 17, .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 5, .fixed 3, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto186 : Prefix 186 189680708218699351527572640087970085556784297726502536247770908173220439 134124515041709209010246579293670915821387790672613338637377708661858269 :=
  extend block178 upto178 (by decide) (by decide)

private def block186 : List Certificate := [
  .fixed 5, .fixed 3, .fixed 15, .fixed 13, .fixed 3, .fixed 3, .fixed 5, .fixed 33]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto194 : Prefix 194 218891372916224240383770622034394206676516976977044447743064024284024540807 154779574132295549022161913408339913336108748690510931182857468432566160325 :=
  extend block186 upto186 (by decide) (by decide)

private def block194 : List Certificate := [
  .fixed 3, .fixed 5, .fixed 17, .fixed 37, .fixed 21, .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto202 : Prefix 202 252600454664614554703519770255050826534615034647211566192959636252856146870839 178615494424154021862365837826644966318953674601058941971678881193472687156781 :=
  extend block194 upto194 (by decide) (by decide)

private def block202 : List Certificate := [
  .fixed 7, .fixed 5, .rotate 1 (5), .fixed 3, .fixed 3, .fixed 5, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto210 : Prefix 210 291500705791592279903621431103706619426739073465905170342227677171771709464407399 206122125785899608933621154690034882792159204380873328524386246039799048412764949 :=
  extend block202 upto202 (by decide) (by decide)

private def block210 : List Certificate := [
  .fixed 13, .fixed 3, .fixed 3, .fixed 3, .rotate 3 (1), .fixed 5, .fixed 3, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto218 : Prefix 218 336391561883042826394224427973907183767630356164619919363364546496588299865779267607 237864754541433724555376950146462428097185402901853220058199756251046908395643594365 :=
  extend block210 upto210 (by decide) (by decide)

private def block218 : List Certificate := [
  .fixed 5, .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 3, .fixed 3, .fixed 29]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto226 : Prefix 226 388195570912325630066655086260457786361226004274897921040152344429385726273399810411079 274495720618688732237296066847862951989269162789534235073833994327462092489524295132261 :=
  extend block218 upto218 (by decide) (by decide)

private def block226 : List Certificate := [
  .fixed 3, .fixed 173, .fixed 5, .fixed 5, .fixed 5, .fixed 5, .fixed 15, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto234 : Prefix 234 447977352441261894054093575320140311553671041302876036260416442106964631531203515435117559 316767823729212255568115105765483700133188516673719605421984371254135003686002640939034829 :=
  extend block226 upto226 (by decide) (by decide)

private def block234 : List Certificate := [
  .fixed 3, .fixed 19, .fixed 5, .fixed 5, .fixed 3, .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto242 : Prefix 242 516965476521645313412793919264355659075150020437514670946599534039092755401282583412315252007 365549794087790324236872594757301342090747558972309635122734890593277466791554558119351060405 :=
  extend block234 upto234 (by decide) (by decide)

private def block242 : List Certificate := [
  .fixed 19, .fixed 5, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto250 : Prefix 250 596577711928626250416470128737491110432411569913850627396339601864670932768448570054296365698519 421844145609486304957095406234819983289022549865528645212030641760270942542450274067090184672541 :=
  extend block242 upto242 (by decide) (by decide)

private def block250 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 5, .fixed 5, .fixed 5, .fixed 3, .fixed 3, .rotate 1 (3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto258 : Prefix 258 688450162600158171335293115769145477083343876530563186500704953952296217322034248560074593700838919 486807778483553108130163861922387503414189931797261084265048237856462074416520824718863953761051909 :=
  extend block250 upto250 (by decide) (by decide)

private def block258 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 19, .fixed 5, .fixed 3, .fixed 3, .fixed 13]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto266 : Prefix 266 794470891062870601094677839127465143063068401104700003371186120521347970118694754389756026834402414007 561775754525874677295904139563028944119991892271489425713220454455715473605722489275294935550069230445 :=
  extend block258 upto258 (by decide) (by decide)

private def block266 : List Certificate := [
  .rotate 1 (2), .rotate 5 (3), .fixed 3, .fixed 7, .fixed 3, .fixed 5, .fixed 5, .fixed 93]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto274 : Prefix 274 916818719836390073505086891059979005949303851530947273327162282376681605220756424531529894892306684925159 648288733915080894046365246891873479126967229491367000011972139393657800078929336102865636760826130881621 :=
  extend block266 upto266 (by decide) (by decide)

private def block274 : List Certificate := [
  .fixed 3, .fixed 3, .rotate 1 (4), .rotate 2 (3), .fixed 3, .fixed 7, .fixed 13, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto282 : Prefix 282 1058008008220303081954269177605376645400353581598312048719541902676570051076782795214631108949695080001219479 748124637162248825854828199009082431883576062841145246524390135639826645575610848140217669527057804968160189 :=
  extend block274 upto274 (by decide) (by decide)

private def block282 : List Certificate := [
  .fixed 15, .fixed 5, .fixed 3, .fixed 5, .fixed 3, .fixed 5, .rotate 5 (3), .fixed 47]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto290 : Prefix 290 1220940324667509920185153125869713588813002083860600573275078028526479462261002124921259768198053230014722353607 863335182996501229955577695291234234520167649551452123122146204556220555336454839824475087768587946107125976485 :=
  extend block282 upto282 (by decide) (by decide)

private def block290 : List Certificate := [
  .fixed 3, .fixed 15, .rotate 1 (2), .fixed 31, .fixed 31, .fixed 13, .fixed 7, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto298 : Prefix 298 1408964076658298227590584752984471876113559004421551463247391325377654622879145375376338557869444477741909594842999 996288053053325257119910805537885297553841584006312908937710195667742881031623309546596111067280962749818408703501 :=
  extend block290 upto290 (by decide) (by decide)

private def block298 : List Certificate := [
  .fixed 5, .fixed 5, .fixed 5, .fixed 5, .rotate 7 (12), .fixed 3, .fixed 3, .fixed 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto306 : Prefix 306 1625943323523351487129614619790954675321458278100386527986916314407784908323071502182169774521570729260933657726467239 1149715549888354350215147114013024342142898667775635545461994443654370728489937962761932087696554462425344336517863669 :=
  extend block298 upto298 (by decide) (by decide)

private def block306 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 5, .fixed 11, .fixed 21, .fixed 7, .fixed 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto314 : Prefix 314 1876337186381870957849347680654008710849086739368841631745438179435258406550201634372848543459334752122639699106748350807 1326770748283107866823022649660224552947607508771499413150232650266948152934507377403960082605712782357884614523205970525 :=
  extend block306 upto306 (by decide) (by decide)

private def block314 : List Certificate := [
  .fixed 11, .fixed 3, .fixed 5, .fixed 3, .fixed 15, .fixed 29, .fixed 7, .fixed 35]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto322 : Prefix 322 2165291487141355562006660093860106261365170775773365142647707672151973793374024362994765036982297782378796951835529870364039 1531092293803156589959417922560785121077196922223642547139823016413614514115693023586207173394904854286536419815443172122181 :=
  extend block314 upto314 (by decide) (by decide)

private def block322 : List Certificate := [
  .fixed 3, .rotate 1 (3), .fixed 3, .rotate 1 (3), .fixed 7, .fixed 17, .fixed 5, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto330 : Prefix 330 2498744499823937936684727898966881971606696226155724005773822908225198322295217564694324479829028181530379559778502363651750199 1766879180278094421705301459612496369498532300638574727899942610708660882341356814711105674137637596133880670582406897423026349 :=
  extend block322 upto322 (by decide) (by decide)

private def block330 : List Certificate := [
  .rotate 5 (1), .rotate 4 (5), .fixed 151, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto338 : Prefix 338 2883548987505337237578613988747687935127866079812929729297848988384206711954887695632887454957661539188275633187439892124249365607 2038977042948627159491327924974898249616185197739993012353986632934778244607411648483592361747660391033644007315677744183000284565 :=
  extend block330 upto330 (by decide) (by decide)

private def block338 : List Certificate := [
  .rotate 1 (3), .fixed 15, .fixed 3, .fixed 3, .fixed 19, .fixed 21, .fixed 21, .rotate 1 (2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto346 : Prefix 346 3327613032836659348227783858286932910255585849407894751885711958772466320397618105542787428696661587195088550318745857009020116160279 2352977740683535463958570720119572967560708219659651297681772674464123385616070700993250874351125953615229050561621534380284905361661 :=
  extend block338 upto338 (by decide) (by decide)

private def block346 : List Certificate := [
  .fixed 7, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 5, .fixed 5, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto354 : Prefix 354 3840062556344517382517624993849131830747010942350630730746382302574437749532139338908681059828492513961592998792199531548517089799596359 2715334273771756976781031119690062229666807669302039857531753312344965452222700981534563025408837602811583290704103934997104597787072229 :=
  extend block346 upto346 (by decide) (by decide)

private def block354 : List Certificate := [
  .fixed 13, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 7, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto362 : Prefix 362 4431428862408540222765991015118039845749140371886778455386573291458942390493768399482512400254651664450091125517647940661131712608618038007 3133493398954866867669845953551611693462528489666334335940345640673415667741611316620184738070924242518613502243485379365124325561375990605 :=
  extend block354 upto354 (by decide) (by decide)

private def block362 : List Certificate := [
  .fixed 5, .fixed 19, .fixed 3, .fixed 15, .fixed 3, .fixed 5, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto370 : Prefix 370 5113865067156899072554571113821224132862677242146399986885374831961316944192059200863480401212808192282891197254366931323414447833255416263719 3616048667059642593534025449367440204193528210267280521635301337583809335608367236678711653170821167028877170005691423683418474593230106085941 :=
  extend block362 upto362 (by decide) (by decide)

private def block370 : List Certificate := [
  .fixed 7, .fixed 17, .fixed 7, .fixed 3, .fixed 3, .fixed 7, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto378 : Prefix 378 5901395856070199121187752299358677531283683788296573698087267169510068294655245824028056900487180399242791991540413921099279611667864141750293719 4172917028293428598071397698724072444027638092119952055632801803226075299876388049515916627574389555827081735573065659445285554556261981047185309 :=
  extend block370 upto370 (by decide) (by decide)

private def block378 : List Certificate := [
  .fixed 13, .fixed 3, .rotate 1 (4), .fixed 7, .fixed 3, .fixed 15, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto386 : Prefix 386 6810205704039942628951593598888800049877238229017003901192719428239786850715209488869176799681804967917989675346440410581637348450267386324422688007 4815542634601949542531799410302130232967690164778214404919731645621553312248016200774131109509192376603285293974147765308435846539451732898345760645 :=
  extend block378 upto378 (by decide) (by decide)

private def block386 : List Certificate := [
  .fixed 3, .fixed 3, .rotate 1 (4), .fixed 3, .fixed 3, .fixed 3, .fixed 3, .rotate 1 (3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto394 : Prefix 394 7858971481066237723611017825365375898880801632601834205402700132921544515657057094909205998775902445796960842557800693397288400831996895954242031666359 5557132027413621478653098448090959564772270422515967303325314686245469296258910819305297784456980428210635402164430948100275521620972743502709960599021 :=
  extend block386 upto386 (by decide) (by decide)

private def block394 : List Certificate := [
  .fixed 15, .rotate 1 (4), .fixed 3, .fixed 3, .fixed 3, .rotate 1 (5), .fixed 3, .fixed 11]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto402 : Prefix 402 9069246278944734293104485618878044898508395206784287656030814760672034131281393172315734853410591740644724894322026653740060232922775967663808980120290279 6412925544092684584416133077297557035616967099893261489823008228195625946329470837462112869132245904962696650812459339959952643514756006550394396185509589 :=
  extend block394 upto394 (by decide) (by decide)

private def block402 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .rotate 1 (3), .fixed 11, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto410 : Prefix 410 10465902346930742308004852793167438447502789187827435353225354831115394465954212063795263111629824092801566731086776200615336111504482634687139608816783315607 7400510520750930596794738918102932728142415261006401243288448170023066096594913087520458945680827317346523724402175913882837250340506810586411630488117466685 :=
  extend block402 upto402 (by decide) (by decide)

private def block410 : List Certificate := [
  .fixed 13, .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 7, .fixed 3, .fixed 23]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto418 : Prefix 418 12077642239111797678703307018829605090373320214357653613334403444292404541677029440226561315085963592501267362949245413483444132615940037652991444765587825920199 8540182728021029816016544295357707070719311594234287141493379365198390079844583373527772161202805591971983415263460192161454226940301344660712471188891371044901 :=
  extend block410 upto410 (by decide) (by decide)

private def block418 : List Certificate := [
  .fixed 11, .fixed 7, .fixed 11, .fixed 11, .fixed 5, .rotate 1 (7), .fixed 5, .fixed 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto426 : Prefix 426 13937588678032667590481308294876571106852364024579544442352548349358603725700826019809387962346090355922369735276698120383693913702683298968917440119879534328594039 9855363467625747656752495322103875856677357437331106354882116498990772129074552618137961553569091972308351514690308659578404295051857411231651605340350154068349069 :=
  extend block418 upto418 (by decide) (by decide)

private def block426 : List Certificate := [
  .rotate 1 (2), .rotate 1 (2), .rotate 5 (6), .fixed 3, .fixed 13, .fixed 3, .fixed 3, .fixed 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto434 : Prefix 434 16083965256807459287617751068980544227702537711044579928821227460756384407054211549830593481986073184770822173241946681677369292968763911070093072906896217027371600807 11373080901457384774862563585163577380898599763368502499246820946455985838561953876747834105046570933238245675969200929693286395035616512259981291850292888903503780725 :=
  extend block426 upto426 (by decide) (by decide)

private def block434 : List Certificate := [
  .fixed 3, .fixed 5, .rotate 3 (10), .rotate 7 (8), .rotate 10 (11), .fixed 5, .fixed 5, .fixed 33]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto442 : Prefix 442 18560881968767129985243294252295253162197621666181420658315254137164518247136834427678485068823966109135172865551471193957563780392039850691588437217118114570052498737239 13124525504918354404443741624783446193681127449569814553024476490093708666928365699214382419262189287864963201716943182557392921466806403290607179143632653444489294607581 :=
  extend block434 upto434 (by decide) (by decide)

private def block442 : List Certificate := [
  .fixed 3, .fixed 7, .fixed 7, .fixed 3, .fixed 3, .fixed 3, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto450 : Prefix 450 21419241707992011195511473949397653168631827700235648395115874453060393300811499875329421938829374903868804716024224515880346925203121018934181986455481397317623556171172999 15145691059594879525343302972436511743930640178203802625687746622747193345649495454939520563994461391625234296535676463470301738086299553780848424750460231782051742473367749 :=
  extend block442 upto442 (by decide) (by decide)

private def block450 : List Certificate := [
  .fixed 13, .fixed 11, .fixed 5, .fixed 3, .fixed 3, .rotate 1 (2), .rotate 1 (4), .fixed 31]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto458 : Prefix 458 24717786370140812152490255694310639461347966968450272066543060803577556704618223719295725238924029815098491507119089539854726394120621263810195320781188315386423013769034903607 17478114358246986053891767186450109769049765084519738660229106578173771027170850826634507516467189183746232513238968921901545648358668218256695791554851963843834266324971774765 :=
  extend block450 upto450 (by decide) (by decide)

private def block458 : List Certificate := [
  .fixed 15, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto466 : Prefix 466 28524304051900789231962559559760528540742385249763913729142297051454047376736129360567391596296391577248755330410713304767838378468271735315946465999504860474534840265910107589479 20169728823725962311311573989860454236971684976895600210101763303465909018161816204440766734482572323581760695043473600197920207904165037568673162605874415815552961287274954711061 :=
  extend block458 upto458 (by decide) (by decide)

private def block466 : List Certificate := [
  .fixed 5, .fixed 3, .fixed 3, .fixed 15, .fixed 3, .fixed 3, .fixed 3, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto474 : Prefix 474 32917022158107140632872641241707955625377251230260587993158144254317167095196788663871050606400796956115248552802456034612545634025991461933338411568107827799297819243846495123355159 23275849584465402260267502492531777739355555413572438122718774623093080833187708729073818177085371994224168095847655295659478018375758094686030572951387520999184273491248972764789629 :=
  extend block466 upto466 (by decide) (by decide)

private def block474 : List Certificate := [
  .rotate 1 (3), .fixed 3, .fixed 29, .fixed 29, .fixed 19, .fixed 3, .fixed 15, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto482 : Prefix 482 37986215046151588389545796030371421031156807177335468780190769327184959373809717381977831832394923390965419581178703853229572893827615678799337211003130433775529208872558589462244264007 26860310250744250482386386564807681650762073975577616698017255813286111815589597711534981735589784798762366400847499167717437435285416937102641712512738593358642836055940027295612520805 :=
  extend block474 upto474 (by decide) (by decide)

private def block482 : List Certificate := [
  .fixed 3, .fixed 11, .fixed 3, .fixed 3, .fixed 31, .fixed 5, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto490 : Prefix 490 43836059246236774894395215746407378161999330105393900711752154645427188800209318662013754063533135192377138081431671444170892506931434467342973208159200952469132907741113368392934757308919 30996774753509280591271629828285572093201694012261156097073790489757549942109562571402639849052434572399776602409918191890627140841352769658353850209127385348352833624281300250164084219341 :=
  extend block482 upto482 (by decide) (by decide)

private def block490 : List Certificate := [
  .fixed 5, .fixed 3, .fixed 3, .rotate 1 (4), .fixed 3, .fixed 3, .fixed 3, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto498 : Prefix 498 50586774383942192076543689425558084027526195784817384085893206270053648690482179926246490211485405617079826380552567667869356723425981547698112282878506896018945600004035954566857247690228519 35770251205239459058076978435454985387873104128075398558406456207924399347082619617800934850824773906764543436814644745942616003093485810768803240499620489953405811359584564548662057576598709 :=
  extend block490 upto490 (by decide) (by decide)

private def block498 : List Certificate := [
  .fixed 3, .fixed 7, .fixed 11, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 15]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto506 : Prefix 506 58377093803010043419556523201878282560387067936349155841220048283487265161627635425569787690300094548974927266019581657049793487941075774609154231468588798804910753271749750456784870899766402007 41278838894071582243740241842885224852033468962104997675244953390154267088983400929379707415211940035971710726307497626899586976942741784274429281182711836278844957956126963207855764279310690845 :=
  extend block498 upto498 (by decide) (by decide)

private def block506 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 7, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto514 : Prefix 514 67367115661899206163976151231278112516602648872351141023383849825938033942869600798927608748116097624111448985160216679667793815727278017917416285002468595313970990329999207991175174161082737687559 47635744313507400669817181009711114024261235309165039241834117805781816296287497589884564556219727976737447413615415446797377428775920925566880621681608959445297128075559155957301003316266960636421 :=
  extend block506 upto506 (by decide) (by decide)

private def block514 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 7, .fixed 3, .fixed 43, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto522 : Prefix 522 77741593096737880903185058964371739965876896411625280391829121479084207682806357694327034925538286358130063153947624028754977013555790891600923783738617290403523717930065814272065694197018579525041079 54971607658948646301386783144964782698772613513307493180078896702918825851648683235325858118170150873214978343601463118106546653220435805362395962991295556488036606954237309847762149971207793263738989 :=
  extend block514 upto514 (by decide) (by decide)

private def block522 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 7, .fixed 5, .fixed 5, .fixed 7, .rotate 1 (13), .fixed 11]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto530 : Prefix 530 89713731066519852663069394068733756642509421856366701221029782803013349727924593909652599376462434341184468768206572968966563805849566961629448129018079350657071056520305619670755819928185279689159717607 63437187602682424324399677932108349523269571733121537964771804961050519250986284166068450383803797887962108271068674822879508040438954143467279374411333390578234799128061780005161563765770477159394156885 :=
  extend block522 upto522 (by decide) (by decide)

private def block530 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 5, .fixed 5, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto538 : Prefix 538 103529567909170813235301177570259790793715906945350761583787977525555926501817298565381405353402723691440518828447231258563385876973386717929491539963079832040969595700714755034237944131431615742710789077399 73206459521887858721710926946869890385070387007408741503853482846155596296812320278959756417051464592557399729834907144139834172119899861125435035674715741431726470157176339888646596823549159434147593306301 :=
  extend block530 upto530 (by decide) (by decide)

private def block538 : List Certificate := [
  .fixed 7, .fixed 5, .rotate 5 (3), .fixed 87, .fixed 3, .fixed 3, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto546 : Prefix 546 119473031653452051953684895846685729842191514105512922500990105034708736169747434619856232125227366677488017543559336665809178335463482422923671607669265108095928256367568307003890916771852156381808561435600839 84480190851070986282430085297009921396021703336977954573908954432658597076002166615635392836827006336013351326121211775662545755118324000784608563889247554278821768326582368169718167572811964216529163281314469 :=
  extend block538 upto538 (by decide) (by decide)

private def block546 : List Certificate := [
  .fixed 13, .fixed 5, .fixed 79, .fixed 17, .rotate 1 (3), .fixed 193, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto554 : Prefix 554 137871774998515758783739134505897761978098213561854967215380997422076355983962037734015526491107027743097480804748646065112533235738981742667199105758791971662869166878578125567735083716773257032991337185894290807 97490067035676396282065596721822502421118660580485552169549429561805174870110203462122964373941948260294814872944148554207433661572373777005577157293156002922018888922405895691514876732428183156715220279043590925 :=
  extend block546 upto546 (by decide) (by decide)

private def block554 : List Certificate := [
  .rotate 7 (3), .fixed 5, .fixed 5, .fixed 5, .fixed 3, .fixed 3, .fixed 3, .fixed 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto562 : Prefix 562 159103908875255532184383007534910170636995496258866526653627170034971080096756021797619297714505384788167815360662393999803197544864449467555524844374038266033842922649622789336859282718239566763915621303960575990439 112503452878979710238517416186897870784049538288176990225705467805368739141510098793123285252136171465373880350026221310343602782908764220340435254907738138124455518994688077045639998031054550550885147672853022612981 :=
  extend block554 upto554 (by decide) (by decide)

private def block562 : List Certificate := [
  .fixed 67, .fixed 67, .fixed 5, .fixed 5, .rotate 1 (2), .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto570 : Prefix 570 183605772970269885625019206956151831017330824584518409903318538839359204355300465192414935547012722938517915828723597927126824854240338946577333003208534400211083069868497820316610044521764743272301593993433318798675799 129828887132275549938852816214083421062290746065895666234911940297965963164127783897060809058000767929093197629115386447987963404043052337899085278586372518239618746900981118504772866212960218907538303699252109051789149 :=
  extend block562 upto562 (by decide) (by decide)

private def block570 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 3, .fixed 19, .fixed 3, .rotate 1 (2), .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto578 : Prefix 578 211880902903782572755739980444391678083829134575037986161902940193450486854936640076025038001954967765664886698531671345510356078595806279900774730177804323805323828785323835022578654518833795496669275552800745933095881607 149822423247193105649725911393636081008012736910505310658098153398384916122664321107109380529647634054002084690118805934756799424662899489171324071053418978310381909468213216066430841969758061564748651583789260992742064965 :=
  extend block570 upto570 (by decide) (by decide)

private def block578 : List Certificate := [
  .fixed 3, .fixed 59, .fixed 3, .fixed 3, .fixed 3, .fixed 7, .fixed 5, .fixed 7]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto586 : Prefix 586 244510378345192118690238312413621040356907803968769251512426089664703022471392527347267701439320485788854340732189720009121023787874706206666547461292182981136943487335193837118235450704689678238413071686338067373473848698679 172894946598373711644233762895439823399825636103977062603779034109795895239591462429820328070404311697550476639199472933322898548097581967451370078910366914597662483907571150359542686860234590085501036389389107933515291180461 :=
  extend block578 upto578 (by decide) (by decide)

private def block586 : List Certificate := [
  .fixed 7, .fixed 11, .fixed 5, .rotate 7 (8), .fixed 11, .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto594 : Prefix 594 282164764729448801185962256785338236180193521950825141207353545570127094481500121622106851435937838645370143540060238358854315940851332366686915869556448982427708979060984902710608687534557369853333188056758576948242888302393959 199520618552100016044340112655426162567317776051252619739450347264551064721572424979691551483866046051339196039551501646248690167705184927539391899738492366026724196047427639301696194205868747200606631244703446766015653280187029 :=
  extend block586 upto586 (by decide) (by decide)

private def block594 : List Certificate := [
  .fixed 5, .fixed 3, .fixed 3, .fixed 11, .fixed 3, .fixed 17, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto602 : Prefix 602 325617893987405571376481754091967910930902967423448244184034479161837002328628668959383959289370826476271356790888782876397871474718649676450494246920680833538595024892889242534205307179428500121068260604427711460204919627113930007 230246620914176820141456845770598896162861313737509419202263096964257818892799338835101620592053346738933734679165793700298055130633235308798490800928141280027925124576247588183007048570885674034909966955351388178874130370044651005 :=
  extend block594 upto594 (by decide) (by decide)

private def block602 : List Certificate := [
  .fixed 11, .fixed 13, .fixed 13, .fixed 3, .rotate 1 (4), .rotate 1 (2), .fixed 3, .fixed 915]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto610 : Prefix 610 375762767496701299919658758259874183876025844213137322963234581599214330560143002479007466913082497815778500366542115379124784827509380875291503674030596125454556231017415124899570213876372954582342919404321522266499529006801172834119 265704401014341498343225155679158470745779388735309818506791874446406258451225715443282290471678078270683478480561286378642309372060585841168530844879175298659859567036793669335550832354607861967538901259844257254973980431378247072741 :=
  extend block602 upto602 (by decide) (by decide)

private def block610 : List Certificate := [
  .fixed 3, .rotate 1 (3), .fixed 3, .fixed 3, .fixed 7, .fixed 3, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto618 : Prefix 618 433629908073299312701714830550140716225022893318993047251328523131014175629402696232105657433737913108581913151632810258727125293074350811436718789337061008093724351999072161244861492608027210159523607924326432267828996268928926336643319 306622648523929174911261688196903104641733251739233793047418620848055857994895582822208928102695910271021995232833045315159524717302785427473175796499767366512197912435335318165637477530168901824865857143893317520851794543680127077292109 :=
  extend block610 upto610 (by decide) (by decide)

private def block618 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 7, .fixed 3, .fixed 47, .fixed 5, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto626 : Prefix 626 500408538153819910156478994796104126649492542864273763390710152458608759462000151308847449671066638644805711998483896496455723463422973327017098191391294372744032447650698256661445262899449524151135661201753298515552395194814974191313556007 353842270692213253506097644954070503598089426727687061866902581666782013719851051351113659748220608774681111815210853732407712881458042322718203700629886661779777731090809920369476313518982558098033231605151628574805715929426435268948021045 :=
  extend block618 upto618 (by decide) (by decide)

private def block626 : List Certificate := [
  .fixed 13, .fixed 3, .fixed 5, .fixed 7, .fixed 111, .fixed 21, .fixed 3, .fixed 5]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto634 : Prefix 634 577471019399600103021264058279873612012798169442478603959832264608711377404972545207713724814753467258192683064337264924099646149664818145026919876146764369085605350864553789115146588524472142843200393503215382160515196225820211287849506988759 408333673756165570616861771015309164249090556710499130160612531824845595776850118363602341140518479830071732012758092374153185505677863537631379597351092707926496989480882212771057500163428341876228524406487835482008275330763562620238938993821 :=
  extend block626 upto626 (by decide) (by decide)

private def block634 : List Certificate := [
  .rotate 3 (1), .rotate 1 (4), .fixed 11, .fixed 3, .fixed 1963, .fixed 7, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto642 : Prefix 642 666401055978600365066628566775979352158642438044077444695883042648300470916578855169550329588775830149315711450533205238514495200989736716387738519975174690630415830865247421940622501711977953391529102967049349259936020892201329011204139751471879 471216705672344376278604977654021821472946904354489268518284994823290150744471316740545750562498577503294004061611023388919043665839373064384289337139460355060515746083206982727879985712282787542609619131855356994608974925985221837320466650848389 :=
  extend block634 upto634 (by decide) (by decide)

private def block642 : List Certificate := [
  .fixed 5, .rotate 1 (4), .fixed 3, .fixed 5, .fixed 23, .fixed 23, .fixed 3, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto650 : Prefix 650 769026241128285421686786344795421892517461360704695928700445071383874134726354593893115872631722493238843072821232254507980803362296006505893305225131475446223130783213144660365689251829034033741681741623581445830584007594404107858718289423691559607 543783670012211654059939527350970166670616478534523905370970723413545009113524122668471432546782217920321450615367108232720202237193130838435932263679339898647127244483031377185760732454474173395829624249636675483943275056311615236705198276140047085 :=
  extend block642 upto642 (by decide) (by decide)

private def block650 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 5, .fixed 3, .fixed 3, .fixed 5, .fixed 5, .rotate 1 (2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto658 : Prefix 658 887455615860985398026186375265350087985798251610781057642868916493948103173742284773800547466678168421794756719990571169004608565594390518064157842063202689766802293412138072814583455988203562959947338304510021439144684827921448267631894790800308314599 627525883977386576440793935958041918316069943281936232308831696534236117226856093088099292613236116981473450716129581289535724462677207148182001447996621103578429779617672126065385157372477483815999843774461591653113544806008677997935961490198963487701 :=
  extend block650 upto650 (by decide) (by decide)

private def block658 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 19, .fixed 23, .fixed 3, .fixed 3, .rotate 1 (2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto666 : Prefix 666 1024123011677336021036797390269869206113718664897480635823942029188944727188363870274371938660673974636257910411796297896776810303892564361839532256435710772515443623466824122883368942521135082621745486721662941159327135707413756896739347870294132103487639 724164326326234097001022142156053022766578043930875877560486406829785065734782817899543915204241932214402441804962921441015993309727259855871191235055837074189609318551549150448077285847106561849490423886104427131017546762858958098002862854491327724759869 :=
  extend block658 upto658 (by decide) (by decide)

private def block666 : List Certificate := [
  .fixed 11, .fixed 93, .fixed 33, .fixed 5, .fixed 5, .fixed 13, .fixed 5, .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto674 : Prefix 674 1181837068020029907291066162185053798505143353493441042959771458815125721227268732554340443413870300052073206820456207782309270086083453679172302159768968168280132174678421625669334945085933897141931331729460729587842075461670647537388939810424637647116420807 835685005054590170552603111254149230230712746626287480768569004649875431621822144999980590046402576539303436369476495213351166743700795196468206503252987986993705575178708101944955122482403599896828133164720734447602595850794431636417305798121501995409401125 :=
  extend block666 upto666 (by decide) (by decide)

private def block674 : List Certificate := [
  .fixed 3, .fixed 3, .fixed 3, .fixed 3, .rotate 1 (2), .fixed 3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem upto680 : Prefix 680 233997770441625584699179985631901218284308976523530910560617035073680006828554704822876986504469520420657728566951873900317781082640373241743606824272546166838851865818182875213557876711043959802607140484277515051860728889816614535299927852969049406421841817393 165461410261806520395082339367114539688200596660543333603272333577396468216469203633801909453564776081036164678010107570883414413652220481992413595005873582491986104170181615889404003281773329189721178404369603781461602271545594059622539060743753332843680167865 :=
  extend block674 upto674 (by decide) (by decide)

def tripleExists (n top : Nat) :=
  ∃ x y z : Nat, n<x ∧ x<y ∧ y<top ∧ n*x*y=z^2

private def squareGap (n x y : Nat) : Bool :=
  let s := guess (n*x*y)
  decide (s^2<n*x*y ∧ n*x*y<(s+1)^2)

private theorem fail_window (n len : Nat)
    (checks : ∀ i j : Fin len, i.val<j.val →
      squareGap n (n+1+i.val) (n+1+j.val)=true) :
    ¬tripleExists n (n+len+1) := by
  rintro ⟨x,y,z,lo,ord,hi,sq⟩
  let i : Fin len := ⟨x-(n+1),by omega⟩
  let j : Fin len := ⟨y-(n+1),by omega⟩
  have h := checks i j (by dsimp [i,j];omega)
  rw [show n+1+i.val=x by dsimp [i];omega, show n+1+j.val=y by dsimp [j];omega] at h
  unfold squareGap at h
  simp only [decide_eq_true_eq] at h
  let s := guess (n*x*y)
  change s^2<n*x*y ∧ n*x*y<(s+1)^2 at h
  by_cases small : z≤s
  · have := Nat.pow_le_pow_left small 2
    omega
  · have := Nat.pow_le_pow_left (show s+1≤z by omega) 2
    omega

set_option maxRecDepth 5000 in
private theorem fail8 : ¬tripleExists 8 18 := fail_window 8 9 (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem fail392 : ¬tripleExists 392 450 := fail_window 392 57 (by decide)

private theorem increasing (i j : Nat) (h : i≤j) : boundary i ≤ boundary j := by
  have nonneg (k : Nat) : 0 ≤ boundary k := by
    induction k with
    | zero => decide
    | succ k ih => have := growth k;omega
  induction h with
  | refl => omega
  | @step k h ih =>
    have g := growth k
    have l := nonneg k
    change boundary i ≤ boundary (k+1)
    exact Int.le_trans ih (show boundary k ≤ boundary (k+1) by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2200000 in
set_option exponentiation.threshold 1200 in
/-- For n=d*a² up to the stated bound, the two known failures are exact.
For squarefree d the upper endpoint is the least integer above n with square
product with n. The theorem also holds in the displayed (possibly longer)
interval when d is nonsquare but not squarefree. -/
theorem verified_range (d a : Nat) (hd : 2≤d) (ha : 0<a) (ns : ∀ k : Nat, d≠k^2)
    (cap : d*a^2 ≤ (10^1000)) :
    tripleExists (d*a^2) (d*(a+1)^2) ↔ ¬(d=2 ∧ (a=2 ∨ a=14)) := by
  constructor
  · rintro witness ⟨rfl,small⟩
    rcases small with rfl|rfl
    · exact fail8 witness
    · exact fail392 witness
  · intro allowed
    rcases A305709Farey.natural_dichotomy d a hd ha ns with good | ⟨two,_⟩
    · exact good
    subst d
    apply natural_witnesses
    rcases only_boundaries a ha with good | ⟨j,eq⟩
    · exact good
    rw [eq]
    have early : j < 680 := by
      apply Classical.byContradiction
      intro late
      have cmp := increasing 680 j (by omega)
      have cert := upto680
      have edgeEq := agree cert.1
      have maxval : (((10^1000):Nat):Int) < 2*(edge 233997770441625584699179985631901218284308976523530910560617035073680006828554704822876986504469520420657728566951873900317781082640373241743606824272546166838851865818182875213557876711043959802607140484277515051860728889816614535299927852969049406421841817393 165461410261806520395082339367114539688200596660543333603272333577396468216469203633801909453564776081036164678010107570883414413652220481992413595005873582491986104170181615889404003281773329189721178404369603781461602271545594059622539060743753332843680167865:Int)^2 := by decide
      rw [← edgeEq] at maxval
      have nonneg : 0≤boundary 680 := by rw [edgeEq];omega
      have sqle := Int.mul_nonneg (show 0≤(a:Int)-boundary 680 by omega)
        (show 0≤(a:Int)+boundary 680 by omega)
      have up := Int.ofNat_le.mpr cap
      simp only [Int.natCast_mul,Int.natCast_pow] at up
      change 2*(a:Int)^2≤(((10^1000):Nat):Int) at up
      grind
    have startIndex : 2≤j := by
      by_cases first : j=0 ∨ j=1
      · rcases first with rfl|rfl
        · change (a:Int)=2 at eq;omega
        · change (a:Int)=14 at eq;omega
      · omega
    exact upto680.2 j startIndex early

end A305709Bounded
