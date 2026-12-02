import OMAStatements.S_mo_230843

/-!
# Carving a rectilinear polygon

Erel Segal-Halevi asked whether the remainder of a square after n boundary carvings can
always be partitioned into at most 2n+1 rectangles, even when a single carve disconnects
the region or greatly increases its rectangle number. The bound holds.

Take the grid of all future carving coordinates. At a grid vertex count the occupied quadrants.
Give weight 1 to one occupied quadrant, 3 to three, 2 to two diagonally opposite quadrants,
and 0 to every other configuration. The initial weight is 4. A carving touching the old
boundary adds at most 8: on an exposed side, each end of a run of missing exterior cells saves
two units from the four-corner bound of 12. In the other direction, continue identical maximal
vertical runs in adjacent columns. An endpoint count along each column interface pays for the
starts and ends of the resulting rectangles, four units of weight per rectangle. The proof
identifies their closed union with the repeated closures of differences in the statement.

Segal-Halevi also proposed counting concave vertices for a westward-stretching construction.
The corner invariant above controls an arbitrary carving, including the resulting components.
Akopyan and Segal-Halevi studied a related partition problem allowing the original
rectangles to expand.

Source: https://mathoverflow.net/questions/230843/carving-a-rectilinear-polygon
Earlier corner-count argument: https://cstheory.stackexchange.com/questions/33744
Related expansion theorem: https://doi.org/10.1137/16M110407X
Statement registration: @romechenko
Credit: @jh005479-sudo
-/

/-! Maximal integer intervals and their endpoints. -/

noncomputable section
open Finset
namespace CarvingGrid

abbrev Span := ℤ × ℤ

/-- Maximal intervals of occupied cells in a finite one-dimensional section. -/
def IsRun (S : Finset ℤ) (a : Span) : Prop :=
  a.1 ≤ a.2 ∧ Icc a.1 a.2 ⊆ S ∧ a.1-1 ∉ S ∧ a.2+1 ∉ S

def runs (S : Finset ℤ) : Finset Span := by
  classical
  exact (S ×ˢ S).filter (IsRun S)

theorem mem_runs {S : Finset ℤ} {a : Span} : a∈runs S ↔ IsRun S a := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨h.2.1 (mem_Icc.mpr ⟨le_rfl,h.1⟩),h.2.1 (mem_Icc.mpr ⟨h.1,le_rfl⟩)⟩

theorem run_at {S : Finset ℤ} {z : ℤ} (hz : z∈S) :
    ∃ a∈runs S, z ∈ Icc a.1 a.2 := by
  classical
  let L := S.filter fun i => i ≤ z ∧ Icc i z ⊆ S
  let H := S.filter fun i => z ≤ i ∧ Icc z i ⊆ S
  have zl : z∈L := by simp [L,hz]
  have zh : z∈H := by simp [H,hz]
  let l := L.min' ⟨z,zl⟩
  let r := H.max' ⟨z,zh⟩
  have ll : l∈L := min'_mem _ _
  have rr : r∈H := max'_mem _ _
  obtain ⟨_,lh,lc⟩ := mem_filter.mp ll
  obtain ⟨_,rh,rc⟩ := mem_filter.mp rr
  have negL : l-1∉S := by
    intro h
    have hL : l-1 ∈ L := by
      refine mem_filter.mpr ⟨h,by omega,?_⟩
      intro v hv
      obtain ⟨vl,vr⟩ := mem_Icc.mp hv
      rcases le_or_gt l v with yes|no
      · exact lc (mem_Icc.mpr ⟨yes,vr⟩)
      · rwa [show v=l-1 by omega]
    have : l ≤ l-1 := min'_le _ _ hL
    omega
  have negR : r+1∉S := by
    intro h
    have hH : r+1 ∈ H := by
      refine mem_filter.mpr ⟨h,by omega,?_⟩
      intro v hv
      obtain ⟨vl,vr⟩ := mem_Icc.mp hv
      rcases le_or_gt v r with yes|no
      · exact rc (mem_Icc.mpr ⟨vl,yes⟩)
      · rwa [show v=r+1 by omega]
    have : r+1 ≤ r := le_max' _ _ hH
    omega
  refine ⟨(l,r),mem_runs.mpr ⟨by omega,?_,negL,negR⟩,mem_Icc.mpr ⟨lh,rh⟩⟩
  intro v hv
  obtain ⟨vl,vr⟩ := mem_Icc.mp hv
  rcases le_or_gt v z with yes|no
  · exact lc (mem_Icc.mpr ⟨vl,yes⟩)
  · exact rc (mem_Icc.mpr ⟨no.le,vr⟩)

theorem run_unique {S : Finset ℤ} {a b : Span} (ha : a∈runs S) (hb : b∈runs S)
    {z : ℤ} (hza : z∈Icc a.1 a.2) (hzb : z∈Icc b.1 b.2) : a=b := by
  have A := mem_runs.mp ha
  have B := mem_runs.mp hb
  obtain ⟨la,ra⟩ := mem_Icc.mp hza
  obtain ⟨lb,rb⟩ := mem_Icc.mp hzb
  apply Prod.ext
  · by_contra! ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact B.2.2.1 (A.2.1 (mem_Icc.mpr ⟨by omega,by omega⟩))
    · exact A.2.2.1 (B.2.1 (mem_Icc.mpr ⟨by omega,by omega⟩))
  · by_contra! ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact A.2.2.2 (B.2.1 (mem_Icc.mpr ⟨by omega,by omega⟩))
    · exact B.2.2.2 (A.2.1 (mem_Icc.mpr ⟨by omega,by omega⟩))

/-- The finite set of input-side transition coordinates and output-side coordinates,
respectively. A transition at j separates cell j−1 from cell j. -/
def beginAt (S : Finset ℤ) : Finset ℤ := S.filter fun i => i-1∉S
def endAt (S : Finset ℤ) : Finset ℤ := (S.filter fun i => i+1∉S).image (·+1)

@[simp] theorem mem_beginAt {S : Finset ℤ} {y : ℤ} : y∈beginAt S ↔ y∈S ∧ y-1∉S := by simp [beginAt]
@[simp] theorem mem_endAt {S : Finset ℤ} {y : ℤ} : y∈endAt S ↔ y-1∈S ∧ y∉S := by
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    simpa using mem_filter.mp hi
  · rintro ⟨h,hn⟩
    refine mem_image.mpr ⟨y-1,mem_filter.mpr ⟨h,?_⟩,by omega⟩
    simpa using hn

theorem endpoints {S : Finset ℤ} :
    (runs S).image Prod.fst=beginAt S ∧ (runs S).image (fun a => a.2+1)=endAt S := by
  classical
  constructor
  · ext y
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have h := mem_runs.mp ha
      exact mem_beginAt.mpr ⟨h.2.1 (mem_Icc.mpr ⟨le_rfl,h.1⟩),h.2.2.1⟩
    · intro h
      obtain ⟨hy,hn⟩ := mem_beginAt.mp h
      obtain ⟨a,ha,hI⟩ := run_at hy
      obtain ⟨lo,hi⟩ := mem_Icc.mp hI
      refine mem_image.mpr ⟨a,ha,?_⟩
      by_contra ne;exact hn ((mem_runs.mp ha).2.1 (mem_Icc.mpr ⟨by omega,by omega⟩))
  · ext y
    constructor
    · intro h
      obtain ⟨a,ha,e⟩ := mem_image.mp h
      have h := mem_runs.mp ha
      apply mem_endAt.mpr
      constructor
      · convert h.2.1 (mem_Icc.mpr ⟨h.1,le_rfl⟩) using 1;omega
      · simpa [←e] using h.2.2.2
    · intro h
      obtain ⟨hy,hn⟩ := mem_endAt.mp h
      obtain ⟨a,ha,hI⟩ := run_at hy
      obtain ⟨lo,hi⟩ := mem_Icc.mp hI
      refine mem_image.mpr ⟨a,ha,?_⟩
      by_contra ne;exact hn ((mem_runs.mp ha).2.1 (mem_Icc.mpr ⟨by omega,by omega⟩))

theorem inj_left {S : Finset ℤ} : Set.InjOn Prod.fst (runs S : Set Span) := by
  intro a ha b hb e
  apply run_unique ha hb (z:=a.1) (mem_Icc.mpr ⟨le_rfl,(mem_runs.mp ha).1⟩)
  exact mem_Icc.mpr ⟨e.ge,e ▸ (mem_runs.mp hb).1⟩
theorem inj_right {S : Finset ℤ} : Set.InjOn (fun a : Span => a.2+1) (runs S : Set Span) := by
  intro a ha b hb e
  change a.2+1=b.2+1 at e
  have f : a.2=b.2 := by omega
  apply run_unique ha hb (z:=a.2) (mem_Icc.mpr ⟨(mem_runs.mp ha).1,le_rfl⟩)
  exact mem_Icc.mpr ⟨f ▸ (mem_runs.mp hb).1,f.le⟩

theorem card_endpoints (S : Finset ℤ) : (beginAt S).card=(runs S).card ∧ (endAt S).card=(runs S).card := by
  rw [←endpoints.1,←endpoints.2]
  exact ⟨card_image_of_injOn inj_left,card_image_of_injOn inj_right⟩
end CarvingGrid
end

/-! An endpoint count for two adjacent columns. -/

noncomputable section
open Finset
namespace CarvingGrid

def flip (a b : Bool) : ℤ := if a=b then 0 else 1
def occ (S : Finset ℤ) (y : ℤ) : Bool := decide (y∈S)
def flag (p : Prop) [Decidable p] : ℤ := if p then 1 else 0
/-- Arguments are the left and right cells below the vertex, and then those above it. -/
def corner (a b c d : Bool) : ℤ :=
  flip a c + flip b d + 2*(flip (a&&b) (c&&d) -
    2*(if ((a&&b&& !(c||d)) || (c&&d&& !(a||b))) then 1 else 0))

theorem transition (S : Finset ℤ) (y : ℤ) :
    flip (occ S (y-1)) (occ S y) = flag (y∈beginAt S)+flag (y∈endAt S) := by
  by_cases h : y∈S <;> by_cases k : y-1∈S <;> simp [flag,flip,occ,h,k]

theorem sum_flag {V F : Finset ℤ} (h : F ⊆ V) : ∑ y ∈ V, flag (y∈F) = (F.card:ℤ) := by
  simp [flag,inter_eq_right.mpr h]
theorem sum_transition (S V : Finset ℤ) (hb : beginAt S ⊆ V) (he : endAt S ⊆ V) :
    ∑ y∈V, flip (occ S (y-1)) (occ S y) = 2*(runs S).card := by
  simp_rw [transition]
  rw [sum_add_distrib,sum_flag hb,sum_flag he,(card_endpoints S).1,(card_endpoints S).2]
  ring

def allOutside (S T : Finset ℤ) (i : ℤ) : Prop := i ∉ S ∪ T
def outerStart (S T : Finset ℤ) : Finset ℤ :=
  (beginAt (S∩T)).filter fun y => y-1∉S∪T
def outerEnd (S T : Finset ℤ) : Finset ℤ :=
  (endAt (S∩T)).filter fun y => y∉S∪T

theorem exterior_count (S T : Finset ℤ) :
    (outerStart S T).card + (outerEnd S T).card ≤ (runs (S∩T)).card + (runs S ∩ runs T).card := by
  classical
  let U := runs (S∩T)
  let A := U.filter fun a => a.1-1∉S∪T
  let B := U.filter fun a => a.2+1∉S∪T
  have ea : A.image Prod.fst=outerStart S T := by
    ext v; simp only [A,outerStart,mem_image,mem_filter]
    rw [←endpoints.1];simp only [mem_image]
    constructor
    · rintro ⟨a,⟨ha,hm⟩,rfl⟩;exact ⟨⟨a,ha,rfl⟩,hm⟩
    · rintro ⟨⟨a,ha,rfl⟩,hm⟩;exact ⟨a,⟨ha,hm⟩,rfl⟩
  have eb : B.image (fun a => a.2+1)=outerEnd S T := by
    ext v;simp only [B,outerEnd,mem_image,mem_filter]
    rw [←endpoints.2];simp only [mem_image]
    constructor
    · rintro ⟨a,⟨ha,hm⟩,rfl⟩;exact ⟨⟨a,ha,rfl⟩,hm⟩
    · rintro ⟨⟨a,ha,rfl⟩,hm⟩;exact ⟨a,⟨ha,hm⟩,rfl⟩
  have ac : (outerStart S T).card=A.card := by rw [←ea];exact card_image_of_injOn (inj_left.mono (filter_subset _ _))
  have bc : (outerEnd S T).card=B.card := by rw [←eb];exact card_image_of_injOn (inj_right.mono (filter_subset _ _))
  have sub : A∩B ⊆ runs S ∩ runs T := by
    intro a ha
    obtain ⟨la,rb⟩ := mem_inter.mp ha
    obtain ⟨hr,l⟩ := mem_filter.mp la
    obtain ⟨_,r⟩ := mem_filter.mp rb
    have run := mem_runs.mp hr
    apply mem_inter.mpr
    constructor
    · exact mem_runs.mpr ⟨run.1,fun x hx => (mem_inter.mp (run.2.1 hx)).1,
        fun h => l (mem_union_left _ h),fun h => r (mem_union_left _ h)⟩
    · exact mem_runs.mpr ⟨run.1,fun x hx => (mem_inter.mp (run.2.1 hx)).2,
        fun h => l (mem_union_right _ h),fun h => r (mem_union_right _ h)⟩
  rw [ac,bc,←card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) (card_le_card sub)

theorem corner_split (S T : Finset ℤ) (y : ℤ) :
    corner (occ S (y-1)) (occ T (y-1)) (occ S y) (occ T y) =
    (flip (occ S (y-1)) (occ S y) + flip (occ T (y-1)) (occ T y)) +
    2*flip (occ (S∩T) (y-1)) (occ (S∩T) y) -
    4*(flag (y∈outerStart S T)+flag (y∈outerEnd S T)) := by
  by_cases a : y-1∈S <;> by_cases b : y-1∈T <;> by_cases c : y∈S <;> by_cases d : y∈T <;>
    simp [corner,occ,flip,outerStart,outerEnd,flag,a,b,c,d]

/-- The unshared maximal runs at an interface are paid for by its corners. -/
theorem interface (S T V : Finset ℤ) (sb : beginAt S ⊆ V) (se : endAt S ⊆ V)
    (tb : beginAt T ⊆ V) (te : endAt T ⊆ V) (ub : beginAt (S∩T)⊆V) (ue : endAt (S∩T)⊆V) :
    2*((runs S).card+(runs T).card-2*((runs S ∩ runs T).card:ℤ)) ≤
    ∑ y∈V, corner (occ S (y-1)) (occ T (y-1)) (occ S y) (occ T y) := by
  simp_rw [corner_split]
  simp_rw [sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [sum_transition S V sb se,sum_transition T V tb te,sum_transition (S∩T) V ub ue,
    sum_add_distrib,sum_flag (F:=outerStart S T) ((filter_subset _ _).trans ub),
    sum_flag (F:=outerEnd S T) ((filter_subset _ _).trans ue)]
  have h := exterior_count S T
  omega
end CarvingGrid
end

/-! A partition of occupied lattice cells with a bound from corner weights. -/

noncomputable section
open Finset
namespace CarvingGrid
abbrev Cells := Finset (ℤ × ℤ)
abbrev Tile := Span × Span
def xs (G : Cells) := G.image Prod.fst
def ys (G : Cells) := G.image Prod.snd
def column (G : Cells) (x : ℤ) := (ys G).filter fun y => (x,y)∈G
@[simp] theorem mem_column {G : Cells} {x y : ℤ} : y∈column G x ↔ (x,y)∈G := by
  simp only [column,mem_filter];exact ⟨And.right,fun h=>⟨mem_image_of_mem _ h,h⟩⟩
def tags (G : Cells) := (xs G).biUnion fun x => runs (column G x)
theorem x_of_run {G : Cells} {s : Span} {x : ℤ} (h : s∈runs (column G x)) : x∈xs G := by
  have H := mem_runs.mp h
  exact mem_image_of_mem _ (mem_column.mp (H.2.1 (mem_Icc.mpr ⟨le_rfl,H.1⟩)))
theorem tag_of_run {G : Cells} {s : Span} {x : ℤ} (h : s∈runs (column G x)) : s∈tags G :=
  mem_biUnion.mpr ⟨x,x_of_run h,h⟩
def series (G : Cells) (s : Span) := (xs G).filter fun x => s∈runs (column G x)
@[simp] theorem mem_series {G : Cells} {s : Span} {x : ℤ} : x∈series G s ↔ s∈runs (column G x) := by
  simp only [series,mem_filter];exact ⟨And.right,fun h=>⟨x_of_run h,h⟩⟩
def tiles (G : Cells) : Finset Tile := (tags G).biUnion fun s => (runs (series G s)).image (Prod.mk s)
@[simp] theorem mem_tiles {G : Cells} {s h : Span} : (s,h)∈tiles G ↔ s∈tags G ∧ h∈runs (series G s) := by
  simp [tiles]
def covers (b : Tile) (z : ℤ×ℤ) : Prop := z.1 ∈ Icc b.2.1 b.2.2 ∧ z.2∈Icc b.1.1 b.1.2
theorem tile_exists {G : Cells} {z : ℤ × ℤ} (h : z∈G) : ∃ b∈tiles G, covers b z := by
  obtain ⟨s,hs,hy⟩ := run_at (mem_column.mpr h)
  obtain ⟨a,ha,hx⟩ := run_at (mem_series.mpr hs)
  exact ⟨(s,a),mem_tiles.mpr ⟨tag_of_run hs,ha⟩,hx,hy⟩
theorem cell_of_tile {G : Cells} {b : Tile} (hb : b∈tiles G) {z : ℤ×ℤ} (hz : covers b z) : z∈G := by
  obtain ⟨s,h⟩ := b
  have H := (mem_tiles.mp hb).2
  have sH := mem_series.mp ((mem_runs.mp H).2.1 hz.1)
  exact mem_column.mp ((mem_runs.mp sH).2.1 hz.2)
theorem unique_tile {G : Cells} {b c : Tile} (hb : b∈tiles G) (hc : c∈tiles G)
    {z : ℤ × ℤ} (h : covers b z) (i : covers c z) : b=c := by
  obtain ⟨s,a⟩ := b;obtain ⟨t,d⟩ := c
  have A := (mem_tiles.mp hb).2
  have D := (mem_tiles.mp hc).2
  have es := run_unique (mem_series.mp ((mem_runs.mp A).2.1 h.1))
    (mem_series.mp ((mem_runs.mp D).2.1 i.1)) h.2 i.2
  change s=t at es
  subst t
  exact congrArg (Prod.mk s) (run_unique A D h.1 i.1)
theorem tile_dims {G : Cells} {b : Tile} (hb : b∈tiles G) : b.1.1 ≤ b.1.2 ∧ b.2.1 ≤ b.2.2 := by
  obtain ⟨s,a⟩ := b
  obtain ⟨hs,ha⟩ := mem_tiles.mp hb
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hs
  exact ⟨(mem_runs.mp hx).1,(mem_runs.mp ha).1⟩
theorem tile_count (G : Cells) : (tiles G).card = ∑ s∈tags G,(runs (series G s)).card := by
  unfold tiles
  rw [card_biUnion]
  · apply sum_congr rfl;intro s _;exact card_image_of_injective _ (Prod.mk_right_injective _)
  · intro a _ b _ e
    refine disjoint_left.mpr ?_;intro v hv hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨y,_,f⟩ := mem_image.mp hw
    exact e (congrArg Prod.fst f).symm
def Tracks (V S : Finset ℤ) := ∀ x∈S, x∈V ∧ x+1∈V
theorem tracks_mono {V S T : Finset ℤ} (h : Tracks V S) (t : T⊆S) : Tracks V T :=
  fun x hx => h x (t hx)
theorem tracks_endpoints {V S : Finset ℤ} (h : Tracks V S) : beginAt S ⊆ V ∧ endAt S ⊆ V := by
  refine ⟨fun y hy => (h y (mem_beginAt.mp hy).1).1,?_⟩
  intro y hy
  have ha := (h (y-1) (mem_endAt.mp hy).1).2
  simpa using ha

def total (G : Cells) (X Y : Finset ℤ) : ℤ :=
  ∑ x∈X, ∑ y∈Y, corner (occ (column G (x-1)) (y-1)) (occ (column G x) (y-1))
    (occ (column G (x-1)) y) (occ (column G x) y)
theorem flip_one {α : Type*} [DecidableEq α] (S T : Finset α) (s : α) :
    flip (decide (s∈S)) (decide (s∈T)) =
    flag (s∈S) + flag (s∈T) - 2*flag (s∈S∩T) := by
  by_cases a:s∈S <;> by_cases b:s∈T <;> simp [a,b,flag,flip]
theorem flip_sum {α : Type*} [DecidableEq α] {S T V : Finset α} (h : S⊆V) (k : T⊆V) :
    ∑ s∈V, flip (decide (s∈S)) (decide (s∈T)) = S.card+T.card-2*((S∩T).card:ℤ) := by
  simp_rw [flip_one];rw [sum_sub_distrib,sum_add_distrib,←mul_sum]
  have hI : S∩T⊆V := (inter_subset_left).trans h
  have summ (F : Finset α) (hf : F⊆V) : ∑ s∈V,flag (s∈F) = (F.card:ℤ) := by
    simp [flag,inter_eq_right.mpr hf]
  rw [summ S h,summ T k,summ (S∩T) hI]
theorem count_le_weight (G : Cells) (X Y : Finset ℤ) (hx : Tracks X (xs G)) (hy : Tracks Y (ys G)) :
    4*((tiles G).card:ℤ) ≤ total G X Y := by
  let D (x : ℤ) (s : Span) := flip (occ (series G s) (x-1)) (occ (series G s) x)
  have ct (s : Span) : ∑ x∈X, D x s = 2*((runs (series G s)).card:ℤ) := by
    have ⟨b,e⟩ := tracks_endpoints (tracks_mono hx (filter_subset _ _ : series G s ⊆ xs G))
    exact sum_transition (series G s) X b e
  have atx (x : ℤ) : 2*(∑ s∈tags G,D x s) ≤
      ∑ y∈Y, corner (occ (column G (x-1)) (y-1)) (occ (column G x) (y-1))
        (occ (column G (x-1)) y) (occ (column G x) y) := by
    let S := column G (x-1)
    let T := column G x
    have su : runs S ⊆ tags G := fun _ h => tag_of_run h
    have tu : runs T ⊆ tags G := fun _ h => tag_of_run h
    have sc : S⊆ys G := filter_subset _ _
    have tc : T⊆ys G := filter_subset _ _
    have ⟨sb,se⟩ := tracks_endpoints (tracks_mono hy sc)
    have ⟨tb,te⟩ := tracks_endpoints (tracks_mono hy tc)
    have ⟨ub,ue⟩ := tracks_endpoints (tracks_mono hy (inter_subset_left.trans sc : S∩T⊆ys G))
    have changeD (s : Span) : D x s = flip (decide (s∈runs S)) (decide (s∈runs T)) := by simp [D,S,T,occ]
    simp_rw [changeD];rw [flip_sum su tu]
    exact interface S T Y sb se tb te ub ue
  have sum := sum_le_sum fun x (_ : x∈X) => atx x
  change _ ≤ ∑ x∈X, _;refine le_trans ?_ sum
  rw [←mul_sum,sum_comm,tile_count,Nat.cast_sum]
  simp_rw [ct];rw [←mul_sum];ring_nf;exact le_rfl
end CarvingGrid
end

/-! The local cost of removing occupied cells at one grid vertex. -/

noncomputable section
open Finset
namespace CarvingGrid

inductive Side | bottom | top | left | right
  deriving DecidableEq
structure Box where
  l : ℤ
  r : ℤ
  b : ℤ
  t : ℤ
  lr : l<r
  bt : b<t

def boxCells (Q : Box) : Cells := Ico Q.l Q.r ×ˢ Ico Q.b Q.t
def Box.lo (Q : Box) : Side → ℤ | .bottom | .top => Q.l | .left | .right => Q.b
def Box.hi (Q : Box) : Side → ℤ | .bottom | .top => Q.r | .left | .right => Q.t
def Box.out (Q : Box) : Side → ℤ → ℤ × ℤ
  | .bottom,u => (u,Q.b-1) | .top,u => (u,Q.t)
  | .left,u => (Q.l-1,u) | .right,u => (Q.r,u)
def gaps (G : Cells) (Q : Box) (s : Side) :=
  (Ico (Q.lo s) (Q.hi s)).filter fun u => Q.out s u∉G
def pay (G : Cells) (Q : Box) (s : Side) (x y : ℤ) : ℤ :=
  match s with
  | .bottom => if y=Q.b then flip (occ (gaps G Q s) (x-1)) (occ (gaps G Q s) x) else 0
  | .top => if y=Q.t then flip (occ (gaps G Q s) (x-1)) (occ (gaps G Q s) x) else 0
  | .left => if x=Q.l then flip (occ (gaps G Q s) (y-1)) (occ (gaps G Q s) y) else 0
  | .right => if x=Q.r then flip (occ (gaps G Q s) (y-1)) (occ (gaps G Q s) y) else 0
def vertexCost (G : Cells) (x y : ℤ) : ℤ :=
  corner (occ (column G (x-1)) (y-1)) (occ (column G x) (y-1)) (occ (column G (x-1)) y) (occ (column G x) y)

def evalSide (s : Side) (a b c d l r u v : Bool) : ℤ :=
  match s with
  | .bottom => if (!u&&v) then flip (l && !a) (r && !b) else 0
  | .top => if (u&& !v) then flip (l && !c) (r && !d) else 0
  | .left => if (!l&&r) then flip (u && !a) (v && !c) else 0
  | .right => if (l&& !r) then flip (u && !b) (v && !d) else 0

set_option maxRecDepth 12000 in
theorem mask_budget : ∀ (s : Side) (a b c d l r u v : Bool),
    ((l && u) = true → a = true) → ((r && u) = true → b = true) →
    ((l && v) = true → c = true) → ((r && v) = true → d = true) →
    corner (a && !(l&&u)) (b && !(r&&u)) (c && !(l&&v)) (d && !(r&&v)) - corner a b c d
        ≤ 3*(if ((l != r) && (u != v)) then 1 else 0) - 2*evalSide s a b c d l r u v := by intro s;cases s <;> decide

theorem enter (L R i : ℤ) (h : L<R) :
    (!(occ (Ico L R) (i-1)) && occ (Ico L R) i) = decide (i=L) := by
  apply Bool.eq_iff_iff.mpr
  simp [occ];omega
theorem leave (L R i : ℤ) (h : L<R) :
    (occ (Ico L R) (i-1) && !(occ (Ico L R) i)) = decide (i=R) := by
  apply Bool.eq_iff_iff.mpr
  simp [occ];omega
theorem edge_axis (L R i : ℤ) (h : L<R) :
    (occ (Ico L R) (i-1) != occ (Ico L R) i) = decide (i=L ∨ i=R) := by
  apply Bool.eq_iff_iff.mpr
  by_cases a : i-1∈Ico L R <;> by_cases b : i∈Ico L R <;> simp [occ,a,b]
  all_goals simp only [mem_Ico] at *; omega

theorem drop_occ (G : Cells) (Q : Box) (x y : ℤ) :
    occ (column (G \ boxCells Q) x) y =
      (occ (column G x) y && !(occ (Ico Q.l Q.r) x && occ (Ico Q.b Q.t) y)) := by
  apply Bool.eq_iff_iff.mpr;simp [occ,boxCells];tauto
theorem reserved (G : Cells) (Q : Box) (inc : boxCells Q ⊆ G) (x y : ℤ) :
    (occ (Ico Q.l Q.r) x && occ (Ico Q.b Q.t) y)=true → occ (column G x) y=true := by
  simp only [occ,Bool.and_eq_true,decide_eq_true_eq,mem_column]
  intro h;exact inc (mem_product.mpr h)
theorem gaps_occ (G : Cells) (Q : Box) (s : Side) (u : ℤ) :
    occ (gaps G Q s) u = (occ (Ico (Q.lo s) (Q.hi s)) u && !decide (Q.out s u∈G)) := by
  apply Bool.eq_iff_iff.mpr;simp [occ,gaps]
theorem column_occ (G : Cells) (x y : ℤ) : occ (column G x) y = decide ((x,y)∈G) := by simp [occ]
theorem pay_translate (G : Cells) (Q : Box) (s : Side) (x y : ℤ) :
    evalSide s
      (occ (column G (x-1)) (y-1)) (occ (column G x) (y-1))
      (occ (column G (x-1)) y) (occ (column G x) y)
      (occ (Ico Q.l Q.r) (x-1)) (occ (Ico Q.l Q.r) x)
      (occ (Ico Q.b Q.t) (y-1)) (occ (Ico Q.b Q.t) y) = pay G Q s x y := by
  cases s with
  | bottom =>
    rw [evalSide,enter _ _ _ Q.bt,pay]
    by_cases e:y=Q.b
    · subst y;simp only [gaps_occ,Box.lo,Box.hi,Box.out,column_occ];rfl
    · simp [e]
  | top =>
    rw [evalSide,leave _ _ _ Q.bt,pay]
    by_cases e:y=Q.t
    · subst y;simp only [gaps_occ,Box.lo,Box.hi,Box.out,column_occ];rfl
    · simp [e]
  | left =>
    rw [evalSide,enter _ _ _ Q.lr,pay]
    by_cases e:x=Q.l
    · subst x;simp only [gaps_occ,Box.lo,Box.hi,Box.out,column_occ];rfl
    · simp [e]
  | right =>
    rw [evalSide,leave _ _ _ Q.lr,pay]
    by_cases e:x=Q.r
    · subst x;simp only [gaps_occ,Box.lo,Box.hi,Box.out,column_occ];rfl
    · simp [e]

theorem local_budget (G : Cells) (Q : Box) (s : Side) (inc : boxCells Q ⊆ G) (x y : ℤ) :
    vertexCost (G \ boxCells Q) x y - vertexCost G x y ≤
      3*flag ((x=Q.l ∨ x=Q.r) ∧ (y=Q.b ∨ y=Q.t)) - 2*pay G Q s x y := by
  have M := mask_budget s _ _ _ _ _ _ _ _ (reserved G Q inc (x-1) (y-1))
    (reserved G Q inc x (y-1)) (reserved G Q inc (x-1) y) (reserved G Q inc x y)
  simp only [vertexCost,drop_occ]
  rw [edge_axis _ _ _ Q.lr,edge_axis _ _ _ Q.bt,pay_translate] at M
  simpa [flag] using M
end CarvingGrid
end

/-! A boundary gap saves four units from the preliminary twelve-unit bound. -/

noncomputable section
open Finset
namespace CarvingGrid
theorem rectangle_bits : ∀ l r u v : Bool,
    corner (l&&u) (r&&u) (l&&v) (r&&v) = (if ((l != r) && (u != v)) then 1 else 0) := by decide

theorem box_occ (Q : Box) (x y : ℤ) : occ (column (boxCells Q) x) y =
    (occ (Ico Q.l Q.r) x && occ (Ico Q.b Q.t) y) := by
  apply Bool.eq_iff_iff.mpr;simp [occ,boxCells]

theorem box_weight (Q : Box) (x y : ℤ) : vertexCost (boxCells Q) x y =
    flag ((x=Q.l ∨ x=Q.r) ∧ (y=Q.b ∨ y=Q.t)) := by
  simp only [vertexCost,box_occ,rectangle_bits,edge_axis _ _ _ Q.lr,edge_axis _ _ _ Q.bt]
  simp [flag]
theorem end_sum (X : Finset ℤ) {a b : ℤ} (ab : a<b) (ha : a∈X) (hb : b∈X) :
    ∑ x∈X,flag (x=a ∨ x=b)=2 := by
  have sub : ({a,b}:Finset ℤ) ⊆ X := by
    intro x hx;simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl <;> assumption
  have h := sum_flag sub
  simpa [ab.ne] using h
theorem four_corners (Q : Box) (X Y : Finset ℤ) (xl : Q.l∈X) (xr : Q.r∈X)
    (yb : Q.b∈Y) (yt : Q.t∈Y) :
    ∑ x∈X,∑ y∈Y,flag ((x=Q.l ∨ x=Q.r) ∧ (y=Q.b ∨ y=Q.t)) = 4 := by
  have split (x y : ℤ) : flag ((x=Q.l ∨ x=Q.r) ∧ (y=Q.b ∨ y=Q.t)) =
      flag (x=Q.l ∨ x=Q.r)*flag (y=Q.b ∨ y=Q.t) := by
    by_cases a : x=Q.l ∨ x=Q.r <;> simp [flag,a]
  simp_rw [split,←mul_sum,end_sum Y Q.bt yb yt]
  rw [←sum_mul,end_sum X Q.lr xl xr];norm_num

theorem square_budget (Q : Box) (X Y : Finset ℤ) (xl : Q.l∈X) (xr : Q.r∈X)
    (yb : Q.b∈Y) (yt : Q.t∈Y) : total (boxCells Q) X Y=4 := by
  change (∑ x∈X,∑ y∈Y,vertexCost (boxCells Q) x y)=_
  simp_rw [box_weight];exact four_corners Q X Y xl xr yb yt

theorem gap_count (G : Cells) (Q : Box) (s : Side) (V : Finset ℤ)
    (bounds : Icc (Q.lo s) (Q.hi s) ⊆ V) (hne : (gaps G Q s).Nonempty) :
    2 ≤ ∑ t∈V,flip (occ (gaps G Q s) (t-1)) (occ (gaps G Q s) t) := by
  have tr : Tracks V (gaps G Q s) := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact ⟨bounds (mem_Icc.mpr ⟨lo,hi.le⟩),bounds (mem_Icc.mpr ⟨by omega,by omega⟩)⟩
  rw [sum_transition _ _ (tracks_endpoints tr).1 (tracks_endpoints tr).2]
  obtain ⟨z,hz⟩ := hne
  obtain ⟨a,ha,_⟩ := run_at hz
  have n := card_pos.mpr (show (runs (gaps G Q s)).Nonempty from ⟨a,ha⟩)
  omega
theorem payments (G : Cells) (Q : Box) (s : Side) (X Y : Finset ℤ)
    (bx : Icc Q.l Q.r ⊆ X) (byy : Icc Q.b Q.t ⊆ Y) (hne : (gaps G Q s).Nonempty) :
    2 ≤ ∑ x∈X,∑ y∈Y,pay G Q s x y := by
  have xl := bx (left_mem_Icc.mpr Q.lr.le);have xr := bx (right_mem_Icc.mpr Q.lr.le)
  have yb := byy (left_mem_Icc.mpr Q.bt.le);have yt := byy (right_mem_Icc.mpr Q.bt.le)
  cases s with
  | bottom => simpa [pay,yb] using (gap_count G Q .bottom X bx hne)
  | top => simpa [pay,yt] using (gap_count G Q .top X bx hne)
  | left => rw [sum_comm];simpa [pay,xl] using (gap_count G Q .left Y byy hne)
  | right => rw [sum_comm];simpa [pay,xr] using (gap_count G Q .right Y byy hne)

theorem carve_budget (G : Cells) (Q : Box) (X Y : Finset ℤ)
    (bx : Icc Q.l Q.r ⊆ X) (byy : Icc Q.b Q.t ⊆ Y) (inc : boxCells Q⊆G)
    (adj : ∃ s, (gaps G Q s).Nonempty) :
    total (G \ boxCells Q) X Y ≤ total G X Y + 8 := by
  obtain ⟨s,hs⟩ := adj
  have sum := sum_le_sum fun x (_:x∈X) => sum_le_sum fun y (_:y∈Y) => local_budget G Q s inc x y
  simp_rw [sum_sub_distrib,←mul_sum] at sum
  have four := four_corners Q X Y (bx (left_mem_Icc.mpr Q.lr.le)) (bx (right_mem_Icc.mpr Q.lr.le))
    (byy (left_mem_Icc.mpr Q.bt.le)) (byy (right_mem_Icc.mpr Q.bt.le))
  rw [four] at sum
  have pp := payments G Q s X Y bx byy hs
  change (∑ x∈X,∑ y∈Y,vertexCost _ x y) ≤ (∑ x∈X,∑ y∈Y,vertexCost G x y)+8
  linarith
end CarvingGrid
end

/-! Closed cells in a real coordinate grid and regularized set subtraction. -/

noncomputable section
open OMA.S_mo_230843
namespace CarvingGrid
structure Grid where
  X : ℤ → ℝ
  Y : ℤ → ℝ
  hx : StrictMono X
  hy : StrictMono Y

def Grid.cell (A : Grid) (z : ℤ×ℤ) : Set (ℝ×ℝ) :=
  Set.Icc (A.X z.1) (A.X (z.1+1)) ×ˢ Set.Icc (A.Y z.2) (A.Y (z.2+1))
def Grid.core (A : Grid) (z : ℤ×ℤ) : Set (ℝ×ℝ) :=
  Set.Ioo (A.X z.1) (A.X (z.1+1)) ×ˢ Set.Ioo (A.Y z.2) (A.Y (z.2+1))
def Grid.shape (A : Grid) (G : Cells) : Set (ℝ×ℝ) := ⋃ z∈G,A.cell z
def Grid.realBox (A : Grid) (Q : Box) : Rectangle where
  left := A.X Q.l
  right := A.X Q.r
  bottom := A.Y Q.b
  top := A.Y Q.t
  horizontal := A.hx Q.lr
  vertical := A.hy Q.bt

theorem shape_mem (A : Grid) (G : Cells) (p : ℝ×ℝ) :
    p∈A.shape G ↔ ∃ z∈G,p∈A.cell z := by simp [Grid.shape]
theorem shape_mono (A : Grid) {G H : Cells} (sub : G ⊆ H) : A.shape G ⊆ A.shape H := by
  intro p hp;obtain ⟨z,hz,h⟩ := (shape_mem _ _ _).mp hp
  exact (shape_mem _ _ _).mpr ⟨z,sub hz,h⟩
theorem shape_closed (A : Grid) (G : Cells) : IsClosed (A.shape G) :=
  G.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
theorem core_closure (A : Grid) (z : ℤ×ℤ) : closure (A.core z)=A.cell z := by
  change closure (_ ×ˢ _) = _ ×ˢ _
  rw [closure_prod_eq,closure_Ioo (A.hx (show z.1<z.1+1 by omega)).ne,
    closure_Ioo (A.hy (show z.2<z.2+1 by omega)).ne]
theorem axis_hit (F : ℤ→ℝ) (_hf : StrictMono F) {l r : ℤ} (h : l<r) {p : ℝ}
    (hp : p∈Set.Icc (F l) (F r)) : ∃ i∈Finset.Ico l r,p∈Set.Icc (F i) (F (i+1)) := by
  let S := (Finset.Ico l r).filter fun i=> F i ≤ p
  have ls : l∈S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,h⟩,hp.1⟩
  let m := S.max' ⟨l,ls⟩
  have hm : m∈S := Finset.max'_mem _ _
  obtain ⟨mm,lo⟩ := Finset.mem_filter.mp hm
  refine ⟨m,mm,lo,?_⟩
  by_contra! bad
  have mr := (Finset.mem_Ico.mp mm).2
  by_cases e:m+1=r
  · rw [e] at bad;exact (not_lt_of_ge hp.2) bad
  · have su : m+1∈S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by have a := (Finset.mem_Ico.mp mm).1;omega,by omega⟩,bad.le⟩
    have mx : m+1 ≤ m := Finset.le_max' _ _ su;omega
theorem axis_between (F : ℤ→ℝ) (hf : StrictMono F) {i l r : ℤ} {p : ℝ}
    (hp : p∈Set.Ioo (F i) (F (i+1))) (h : p∈Set.Icc (F l) (F r)) : i∈Finset.Ico l r := by
  apply Finset.mem_Ico.mpr
  constructor
  · by_contra! bad
    exact (not_lt_of_ge (hf.monotone (show i+1 ≤ l by omega))) (hp.2.trans_le' h.1)
  · by_contra! bad
    exact (not_lt_of_ge (hf.monotone bad)) (hp.1.trans_le h.2)
theorem core_identifies (A : Grid) {z w : ℤ×ℤ} {p : ℝ×ℝ} (h : p∈A.core z) (k : p∈A.cell w) : z=w := by
  have x := Finset.mem_Ico.mp (axis_between A.X A.hx h.1 k.1)
  have y := Finset.mem_Ico.mp (axis_between A.Y A.hy h.2 k.2)
  apply Prod.ext <;> omega
theorem shape_box (A : Grid) (Q : Box) : A.shape (boxCells Q)=(A.realBox Q).region := by
  ext p
  rw [shape_mem]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨ix,iy⟩ := Finset.mem_product.mp hz
    obtain ⟨xl,xr⟩ := Finset.mem_Ico.mp ix
    obtain ⟨yb,yt⟩ := Finset.mem_Ico.mp iy
    exact ⟨⟨(A.hx.monotone xl).trans h.1.1,h.1.2.trans (A.hx.monotone (by omega))⟩,
      ⟨(A.hy.monotone yb).trans h.2.1,h.2.2.trans (A.hy.monotone (by omega))⟩⟩
  · intro hp
    obtain ⟨x,hx,ax⟩ := axis_hit A.X A.hx Q.lr hp.1
    obtain ⟨y,hy,ay⟩ := axis_hit A.Y A.hy Q.bt hp.2
    exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,ax,ay⟩
theorem core_in_cell (A : Grid) (z : ℤ×ℤ) : A.core z ⊆ A.cell z :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
theorem core_nonempty (A : Grid) (z : ℤ×ℤ) : (A.core z).Nonempty :=
  (Set.nonempty_Ioo.mpr (A.hx (by omega))).prod (Set.nonempty_Ioo.mpr (A.hy (by omega)))
theorem included_cells (A : Grid) (G : Cells) (Q : Box)
    (inc : (A.realBox Q).region ⊆ A.shape G) : boxCells Q⊆G := by
  intro z hz
  obtain ⟨p,hp⟩ := core_nonempty A z
  have h : p∈A.shape (boxCells Q) := (shape_mem _ _ _).mpr ⟨z,hz,core_in_cell _ _ hp⟩
  rw [shape_box] at h
  obtain ⟨v,hv,mem⟩ := (shape_mem _ _ _).mp (inc h)
  exact (core_identifies A hp mem).symm ▸ hv

theorem shape_carve (A : Grid) (G : Cells) (Q : Box) :
    A.shape (G \ boxCells Q) = closure (A.shape G \ (A.realBox Q).region) := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨z,hz,hp⟩ := (shape_mem _ _ _).mp hp
    obtain ⟨zg,zq⟩ := Finset.mem_sdiff.mp hz
    have sub : A.core z ⊆ A.shape G \ (A.realBox Q).region := by
      intro v hv
      refine ⟨(shape_mem _ _ _).mpr ⟨z,zg,core_in_cell _ _ hv⟩,?_⟩
      intro vq
      exact zq (Finset.mem_product.mpr ⟨axis_between A.X A.hx hv.1 vq.1,axis_between A.Y A.hy hv.2 vq.2⟩)
    have out := closure_mono sub;rw [core_closure] at out;exact out hp
  · apply closure_minimal _ (shape_closed A _)
    rintro p ⟨hp,hq⟩
    obtain ⟨z,hz,mem⟩ := (shape_mem _ _ _).mp hp
    refine (shape_mem _ _ _).mpr ⟨z,Finset.mem_sdiff.mpr ⟨hz,?_⟩,mem⟩
    intro zq
    apply hq;rw [←shape_box];exact (shape_mem _ _ _).mpr ⟨z,zq,mem⟩
end CarvingGrid
end

/-! Boundary contact forces a gap among cells immediately outside the carving. -/

noncomputable section
open OMA.S_mo_230843
namespace CarvingGrid
theorem adjacent_gap (A : Grid) (G : Cells) (Q : Box) (inc : boxCells Q⊆G)
    (adj : AdjacentToBoundary (A.realBox Q) (A.shape G)) : ∃ s, (gaps G Q s).Nonempty := by
  by_contra neg
  have out (s : Side) {u : ℤ} (hu : u∈Finset.Ico (Q.lo s) (Q.hi s)) : Q.out s u∈G := by
    by_contra hh
    exact neg ⟨s,u,Finset.mem_filter.mpr ⟨hu,hh⟩⟩
  let V : Box := ⟨Q.l,Q.r,Q.b-1,Q.t+1,Q.lr,by have h := Q.bt;omega⟩
  let H : Box := ⟨Q.l-1,Q.r+1,Q.b,Q.t,by have h := Q.lr;omega,Q.bt⟩
  have vc : boxCells V ⊆ G := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    change x∈Finset.Ico Q.l Q.r at hx
    change y∈Finset.Ico (Q.b-1) (Q.t+1) at hy
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hy
    by_cases e:y=Q.b-1
    · subst y;exact out .bottom hx
    by_cases e:y=Q.t
    · subst y;exact out .top hx
    exact inc (Finset.mem_product.mpr ⟨hx,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩)
  have hc : boxCells H ⊆ G := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    change y∈Finset.Ico Q.b Q.t at hy
    change x∈Finset.Ico (Q.l-1) (Q.r+1) at hx
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hx
    by_cases e:x=Q.l-1
    · subst x;exact out .left hy
    by_cases e:x=Q.r
    · subst x;exact out .right hy
    exact inc (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hy⟩)
  obtain ⟨p,q,ne,_,seg⟩ := adj
  have hp := (seg (left_mem_segment ℝ p q)).2
  have hq := (seg (right_mem_segment ℝ p q)).2
  let z : ℝ×ℝ := (1/2:ℝ) • p+(1/2:ℝ) • q
  have mid : z∈segment ℝ p q := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have fr := (seg mid).1
  have here := (seg mid).2
  have zx : z.1=(p.1+q.1)/2 := by change (1/2) * p.1 + (1/2) * q.1 = _;ring
  have zy : z.2=(p.2+q.2)/2 := by change (1/2) * p.2 + (1/2) * q.2 = _;ring
  obtain ⟨⟨px0,px1⟩,⟨py0,py1⟩⟩ := hp
  obtain ⟨⟨qx0,qx1⟩,⟨qy0,qy1⟩⟩ := hq
  change A.X Q.l ≤ _ at px0 qx0;change _ ≤ A.X Q.r at px1 qx1
  change A.Y Q.b ≤ _ at py0 qy0;change _ ≤ A.Y Q.t at py1 qy1
  apply fr.2
  by_cases ex:p.1=q.1
  · have ey : p.2≠q.2 := fun e=>ne (Prod.ext ex e)
    have ym : A.Y Q.b<z.2 ∧ z.2<A.Y Q.t := by
      rcases lt_or_gt_of_ne ey with y|y <;> constructor <;> linarith
    apply interior_mono (shape_mono A hc)
    rw [shape_box,Rectangle.region,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨(A.hx (show Q.l-1<Q.l by omega)).trans_le here.1.1,
      here.1.2.trans_lt (A.hx (show Q.r<Q.r+1 by omega))⟩,ym⟩
  · have xm : A.X Q.l<z.1 ∧ z.1<A.X Q.r := by
      rcases lt_or_gt_of_ne ex with x|x <;> constructor <;> linarith
    apply interior_mono (shape_mono A vc)
    rw [shape_box,Rectangle.region,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨xm,⟨(A.hy (show Q.b-1<Q.b by omega)).trans_le here.2.1,
      here.2.2.trans_lt (A.hy (show Q.t<Q.t+1 by omega))⟩⟩
end CarvingGrid
end

/-! A finite set of real coordinates embeds in a strictly increasing grid. -/

noncomputable section
namespace CarvingGrid

theorem finite_axis (S : Finset ℝ) (hn : S.Nonempty) :
    ∃ F : ℤ→ℝ, StrictMono F ∧ ∀ a∈S, ∃ i∈Finset.Icc (0:ℤ) S.card, F i=a := by
  have npos : 0<S.card := Finset.card_pos.mpr hn
  let last := S.card-1
  let E := S.orderIsoOfFin rfl
  let idx (i : ℤ) : Fin S.card := ⟨min i.toNat last,by have := min_le_right i.toNat last;dsimp [last] at *;omega⟩
  let F (i : ℤ) : ℝ := (E (idx i) : ℝ)+(min i 0 : ℤ)+(max 0 (i-(last:ℤ)) : ℤ)
  refine ⟨F,?_,?_⟩
  · apply strictMono_int_of_lt_succ
    intro i
    have mi : idx i ≤ idx (i+1) := by
      change min i.toNat last ≤ min (i+1).toNat last
      exact min_le_min_right _ (Int.toNat_le_toNat (by omega))
    have mE : (E (idx i) : ℝ) ≤ E (idx (i+1)) := E.monotone mi
    have lhs : min i 0 ≤ min (i+1) 0 := min_le_min_right _ (by omega)
    have rhs : max 0 (i-(last:ℤ)) ≤ max 0 (i+1-(last:ℤ)) := max_le_max_left _ (by omega)
    have bl : ((min i 0 : ℤ):ℝ) ≤ ((min (i+1) 0 : ℤ):ℝ) := by exact_mod_cast lhs
    have br : ((max 0 (i-(last:ℤ)) : ℤ):ℝ) ≤ ((max 0 (i+1-(last:ℤ)) : ℤ):ℝ) := by exact_mod_cast rhs
    change (E (idx i) : ℝ)+_+_ < (E (idx (i+1)) : ℝ)+_+_
    by_cases low:i<0
    · have strict : min i 0 < min (i+1) 0 := by omega
      have rr : ((min i 0:ℤ):ℝ) < ((min (i+1) 0 : ℤ):ℝ) := by exact_mod_cast strict
      linarith
    by_cases high : (last : ℤ) ≤ i
    · have strict : max 0 (i-(last:ℤ)) < max 0 (i+1-(last:ℤ)) := by omega
      have rr : ((max 0 (i-(last:ℤ)) : ℤ):ℝ) < ((max 0 (i+1-(last:ℤ)) : ℤ):ℝ) := by exact_mod_cast strict
      linarith
    · have si : idx i < idx (i+1) := by
        change min i.toNat last < min (i+1).toNat last
        omega
      have strict : (E (idx i) : ℝ) < E (idx (i+1)) := E.strictMono si
      linarith
  · intro a ha
    let t := E.symm ⟨a,ha⟩
    have eq : idx ((t:ℕ):ℤ)=t := by
      apply Fin.ext;change min ((t:ℕ):ℤ).toNat last = (t:ℕ)
      have h:=t.isLt;simp [last];omega
    refine ⟨t,Finset.mem_Icc.mpr ⟨by positivity,by have h:=t.isLt;omega⟩,?_⟩
    have tmax : ((t:ℕ):ℤ)≤last := by dsimp [last];have h:=t.isLt;omega
    have v := E.apply_symm_apply ⟨a,ha⟩
    change (E (idx ((t:ℕ):ℤ)) : ℝ)+_+_=_
    rw [eq,min_eq_right (by positivity),max_eq_left (sub_nonpos.mpr tmax)]
    simp [t,E]
end CarvingGrid
end

/-! The lattice rectangles give a real partition with disjoint interiors. -/

noncomputable section
open OMA.S_mo_230843
namespace CarvingGrid
def tileBox {G : Cells} (v : tiles G) : Box :=
  ⟨v.val.2.1,v.val.2.2+1,v.val.1.1,v.val.1.2+1,
    by have h := (tile_dims v.property).2;omega,by have h := (tile_dims v.property).1;omega⟩
theorem tileBox_cells {G : Cells} (v : tiles G) (z : ℤ×ℤ) :
    z∈boxCells (tileBox v) ↔ covers v z := by
  simp only [boxCells,Finset.mem_product,Finset.mem_Ico,covers,Finset.mem_Icc,tileBox];omega
theorem real_partition (A : Grid) (G : Cells) : HasRectanglePartition (A.shape G) (tiles G).card := by
  let e := (tiles G).equivFin.symm
  let parts (i : Fin (tiles G).card) := A.realBox (tileBox (e i))
  refine ⟨(tiles G).card,le_rfl,parts,?_,?_⟩
  · ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      change p∈(A.realBox _).region at hi
      rw [←shape_box] at hi
      obtain ⟨z,hz,hc⟩ := (shape_mem _ _ _).mp hi
      exact (shape_mem _ _ _).mpr ⟨z,cell_of_tile (e i).property ((tileBox_cells _ _).mp hz),hc⟩
    · intro hp
      obtain ⟨z,hz,hc⟩ := (shape_mem _ _ _).mp hp
      obtain ⟨b,hb,mem⟩ := tile_exists hz
      let v : tiles G := ⟨b,hb⟩
      refine ⟨e.symm v,?_⟩
      change p∈(A.realBox (tileBox (e (e.symm v)))).region
      rw [e.apply_symm_apply,←shape_box]
      exact (shape_mem _ _ _).mpr ⟨z,(tileBox_cells _ _).mpr mem,hc⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro p hp hq
    let b := tileBox (e i)
    let c := tileBox (e j)
    change p∈interior ((A.realBox b).region) at hp
    change p∈interior ((A.realBox c).region) at hq
    rw [Rectangle.region,interior_prod_eq,interior_Icc,interior_Icc] at hp hq
    have h₁ : b.l < c.r := A.hx.lt_iff_lt.mp (hp.1.1.trans hq.1.2)
    have h₂ : c.l < b.r := A.hx.lt_iff_lt.mp (hq.1.1.trans hp.1.2)
    have h₃ : b.b < c.t := A.hy.lt_iff_lt.mp (hp.2.1.trans hq.2.2)
    have h₄ : c.b < b.t := A.hy.lt_iff_lt.mp (hq.2.1.trans hp.2.2)
    let z := (max b.l c.l,max b.b c.b)
    have m₁ : z∈boxCells b := Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_max_left _ _,max_lt b.lr h₂⟩,Finset.mem_Ico.mpr ⟨le_max_left _ _,max_lt b.bt h₄⟩⟩
    have m₂ : z∈boxCells c := Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_max_right _ _,max_lt h₁ c.lr⟩,Finset.mem_Ico.mpr ⟨le_max_right _ _,max_lt h₃ c.bt⟩⟩
    have same := unique_tile (e i).property (e j).property ((tileBox_cells _ _).mp m₁) ((tileBox_cells _ _).mp m₂)
    exact ne (e.injective (Subtype.ext same))
end CarvingGrid
end

/-! Use a common coordinate grid for the full history of a carved region. -/

noncomputable section
open OMA.S_mo_230843
namespace CarvingGrid

def Fits (F : ℤ→ℝ) (d : ℤ) (U : Finset ℝ) := ∀ u∈U, ∃ i∈Finset.Icc 0 d,F i=u
theorem fits_mono {F : ℤ→ℝ} {d : ℤ} {U V : Finset ℝ} (h : Fits F d V) (sub : U⊆V) : Fits F d U :=
  fun u hu => h u (sub hu)
theorem rectangle_same (r s : Rectangle) (a : r.left=s.left) (b : r.right=s.right)
    (c : r.bottom=s.bottom) (d : r.top=s.top) : r=s := by
  cases r;cases s;congr

def Representation (n : ℕ) (P : Set (ℝ × ℝ)) (U V : Finset ℝ) :=
  ∀ (A : Grid) (dx dy : ℤ), Fits A.X dx U → Fits A.Y dy V →
    ∃ G : Cells, A.shape G=P ∧ Tracks (Finset.Icc 0 dx) (xs G) ∧ Tracks (Finset.Icc 0 dy) (ys G) ∧
      total G (Finset.Icc 0 dx) (Finset.Icc 0 dy) ≤ 4+8*(n:ℤ)

theorem grid_representation {n : ℕ} {P : Set (ℝ×ℝ)} (p : Carved n P) :
    ∃ U V : Finset ℝ, 0∈U ∧ 0∈V ∧ Representation n P U V := by
  induction p with
  | square =>
    refine ⟨{0,1},{0,1},by simp,by simp,?_⟩
    intro A dx dy fx fy
    obtain ⟨l,lx,lz⟩ := fx 0 (by simp)
    obtain ⟨r,rx,ro⟩ := fx 1 (by simp)
    obtain ⟨b,byy,bz⟩ := fy 0 (by simp)
    obtain ⟨t,ty,top_eq⟩ := fy 1 (by simp)
    have lr : l<r := A.hx.lt_iff_lt.mp (by rw [lz,ro];norm_num)
    have bt : b<t := A.hy.lt_iff_lt.mp (by rw [bz,top_eq];norm_num)
    let Q : Box := ⟨l,r,b,t,lr,bt⟩
    refine ⟨boxCells Q,?_,?_,?_,?_⟩
    · rw [shape_box];change Set.Icc (A.X l) (A.X r) ×ˢ Set.Icc (A.Y b) (A.Y t) = _;rw [lz,ro,bz,top_eq]
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      have xm := Finset.mem_Ico.mp (Finset.mem_product.mp hz).1
      change l≤z.1 ∧ z.1<r at xm
      obtain ⟨ll,_⟩ := Finset.mem_Icc.mp lx
      obtain ⟨_,rr⟩ := Finset.mem_Icc.mp rx
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have ym := Finset.mem_Ico.mp (Finset.mem_product.mp hz).2
      change b≤z.2 ∧ z.2<t at ym
      obtain ⟨bb,_⟩ := Finset.mem_Icc.mp byy
      obtain ⟨_,tt⟩ := Finset.mem_Icc.mp ty
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · rw [square_budget Q _ _ lx rx byy ty];norm_num
  | @step m P r prev inc adj ih =>
    obtain ⟨U,V,uz,vz,rep⟩ := ih
    let U' := insert r.left (insert r.right U)
    let V' := insert r.bottom (insert r.top V)
    have uinc : U ⊆ U' := fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    have vinc : V ⊆ V' := fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    refine ⟨U',V',uinc uz,vinc vz,?_⟩
    intro A dx dy fx fy
    obtain ⟨G,eq,trx,tryy,cost⟩ := rep A dx dy (fits_mono fx uinc) (fits_mono fy vinc)
    obtain ⟨l,lm,leq⟩ := fx r.left (by simp [U'])
    obtain ⟨rgt,rm,req⟩ := fx r.right (by simp [U'])
    obtain ⟨b,bm,beq⟩ := fy r.bottom (by simp [V'])
    obtain ⟨t,tm,teq⟩ := fy r.top (by simp [V'])
    let Q : Box := ⟨l,rgt,b,t,A.hx.lt_iff_lt.mp (by rw [leq,req];exact r.horizontal),
      A.hy.lt_iff_lt.mp (by rw [beq,teq];exact r.vertical)⟩
    have rQ : A.realBox Q=r := rectangle_same _ _ leq req beq teq
    have ic := included_cells A G Q (by rw [rQ,eq];exact inc)
    have contact := adjacent_gap A G Q ic (by rw [rQ,eq];exact adj)
    have bx : Finset.Icc Q.l Q.r ⊆ Finset.Icc 0 dx :=
      Finset.Icc_subset_Icc (Finset.mem_Icc.mp lm).1 (Finset.mem_Icc.mp rm).2
    have byy : Finset.Icc Q.b Q.t ⊆ Finset.Icc 0 dy :=
      Finset.Icc_subset_Icc (Finset.mem_Icc.mp bm).1 (Finset.mem_Icc.mp tm).2
    refine ⟨G \ boxCells Q,?_,tracks_mono trx (Finset.image_subset_image Finset.sdiff_subset),
      tracks_mono tryy (Finset.image_subset_image Finset.sdiff_subset),?_⟩
    · rw [shape_carve,rQ,eq]
    · have h := carve_budget G Q _ _ bx byy ic contact;omega

theorem complete {n : ℕ} {P : Set (ℝ×ℝ)} (p : Carved n P) : HasRectanglePartition P (2*n+1) := by
  obtain ⟨U,V,uz,vz,rep⟩ := grid_representation p
  obtain ⟨X,hx,xfit⟩ := finite_axis U ⟨0,uz⟩
  obtain ⟨Y,hy,yfit⟩ := finite_axis V ⟨0,vz⟩
  let A : Grid := ⟨X,Y,hx,hy⟩
  obtain ⟨G,eq,trx,tryy,cost⟩ := rep A U.card V.card xfit yfit
  have budget := count_le_weight G _ _ trx tryy
  have bound : (tiles G).card ≤ 2*n+1 := by omega
  obtain ⟨t,leq,parts,cover,dis⟩ := real_partition A G
  exact ⟨t,leq.trans bound,parts,eq ▸ cover,dis⟩
end CarvingGrid
end

theorem OMA.solution : type_of% @OMA.S_mo_230843.main :=
  fun _ _ h => CarvingGrid.complete h
