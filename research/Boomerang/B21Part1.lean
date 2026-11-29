import research.Boomerang.Labels21

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_0 : verify mark21 false (1) 462 ⟨97015264662092710086807496077312,94559182012419476920052875923456⟩ 10=true :=
  by decide +kernel
theorem cert21_1 : verify mark21 false (1) 462 ⟨94768728746419375781502178833408,96810591107953273989577944397824⟩ 9=true :=
  by decide +kernel
theorem cert21_2 : verify mark21 false (1) 462 ⟨209546733999898861449302909952,204673554139436097229551679488⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_0 cert21_1
theorem cert21_3 : verify mark21 false (1) 462 ⟨205126159588892693985105119232,209103717648947701065689161728⟩ 10=true :=
  by decide +kernel
theorem cert21_4 : verify mark21 false (1) 462 ⟨452605449456596755553439744,443016350951160383613748224⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_2 cert21_3
theorem cert21_5 : verify mark21 false (1) 462 ⟨205576847218648203466270620672,208660701297996540682075413504⟩ 10=true :=
  by decide +kernel
theorem cert21_6 : verify mark21 false (1) 462 ⟨209104695238860268280231065344,205125200679042150347911150080⟩ 9=true :=
  by decide +kernel
theorem cert21_7 : verify mark21 false (1) 462 ⟨443993940863727598155651840,451646539606053118359470592⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_5 cert21_6
theorem cert21_8 : verify mark21 false (1) 462 ⟨977589912567214541903616,958909850543637193969152⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_4 cert21_7
theorem cert21_9 : verify mark21 false (1) 462 ⟨206025617028702625673048183808,208217684947045380298461665280⟩ 10=true :=
  by decide +kernel
theorem cert21_10 : verify mark21 false (1) 462 ⟨208662652326696780982859679744,205574929398947116191882682368⟩ 9=true :=
  by decide +kernel
theorem cert21_11 : verify mark21 false (1) 462 ⟨444967379651400684398014464,450687629755509481165501440⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_9 cert21_10
theorem cert21_12 : verify mark21 false (1) 462 ⟨451648651108975456347332352,443991865301280534005881344⟩ 10=true :=
  by decide +kernel
theorem cert21_13 : verify mark21 false (1) 462 ⟨961021353465975181830912,975514350120150392133120⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_11 cert21_12
theorem cert21_14 : verify mark21 false (1) 462 ⟨2111502922337987861760,2075562447064149770496⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_8 cert21_13
theorem cert21_15 : verify mark21 false (1) 462 ⟨206472469019055960605437808640,207774668596094219914847917056⟩ 10=true :=
  by decide +kernel
theorem cert21_16 : verify mark21 false (1) 462 ⟨208220605263408399557188753152,206022740299150994761466276352⟩ 9=true :=
  by decide +kernel
theorem cert21_17 : verify mark21 false (1) 462 ⟨445936667314179642340836096,449728719904965843971532288⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_15 cert21_16
theorem cert21_18 : verify mark21 false (1) 462 ⟨450691843776235338681702144,444963228526506556098473472⟩ 10=true :=
  by decide +kernel
theorem cert21_19 : verify mark21 false (1) 462 ⟨963123871269494710169856,973438787673086242362624⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_17 cert21_18
theorem cert21_20 : verify mark21 false (1) 462 ⟨451650753626778975875671296,443989789738833469856110848⟩ 10=true :=
  by decide +kernel
theorem cert21_21 : verify mark21 false (1) 462 ⟨444965308649582111436032064,450689736765872409923601792⟩ 9=true :=
  by decide +kernel
theorem cert21_22 : verify mark21 false (1) 462 ⟨975518910748641579921216,961016860906565952069504⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_20 cert21_21
theorem cert21_23 : verify mark21 false (1) 462 ⟨2080123075555337558592,2107010362928758100352⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_19 cert21_22
theorem cert21_24 : verify mark21 false (1) 462 ⟨4560628491187788096,4492559409229761408⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_14 cert21_23
theorem cert21_25 : verify mark21 false (1) 462 ⟨206917403189708208263439495168,207331652245143059531234168832⟩ 10=true :=
  by decide +kernel
theorem cert21_26 : verify mark21 false (1) 462 ⟨207778554048995124003218285568,206468633379653786056661932032⟩ 9=true :=
  by decide +kernel
theorem cert21_27 : verify mark21 false (1) 462 ⟨446901803852064471984116736,448769810054422206777563136⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_25 cert21_26
theorem cert21_28 : verify mark21 false (1) 462 ⟨449735027458376402556549120,445930440626838449891524608⟩ 10=true :=
  by decide +kernel
theorem cert21_29 : verify mark21 false (1) 462 ⟨965217403954195778985984,971363225226022092592128⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_27 cert21_28
theorem cert21_30 : verify mark21 false (1) 462 ⟨450696039826723559278857216,444959077401612427798932480⟩ 10=true :=
  by decide +kernel
theorem cert21_31 : verify mark21 false (1) 462 ⟨445932525291094187286006528,449732924940572883028210176⟩ 9=true :=
  by decide +kernel
theorem cert21_32 : verify mark21 false (1) 462 ⟨973447889481759487074048,963114886150676250647040⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_30 cert21_31
theorem cert21_33 : verify mark21 false (1) 462 ⟨2084664255737394481920,2102517803519528338944⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_29 cert21_32
theorem cert21_34 : verify mark21 false (1) 462 ⟨451652847159463676944487424,443987714176386405706340352⟩ 10=true :=
  by decide +kernel
theorem cert21_35 : verify mark21 false (1) 462 ⟨444963237628315229343184896,450691834791116520222179328⟩ 9=true :=
  by decide +kernel
theorem cert21_36 : verify mark21 false (1) 462 ⟨975523451928823636844544,961012368347156722308096⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_34 cert21_35
theorem cert21_37 : verify mark21 false (1) 462 ⟨963119388560527767469824,973443338577422864718336⟩ 10=true :=
  by decide +kernel
theorem cert21_38 : verify mark21 false (1) 462 ⟨2107020213371045161728,2080113351400772126208⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_36 cert21_37
theorem cert21_39 : verify mark21 false (1) 462 ⟨4502409851516822784,4550904336622355712⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_33 cert21_38

end A256174Search
