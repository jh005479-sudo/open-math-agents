import research.Boomerang.B20Part1

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_40 : verify mark20 false (1) 420 ⟨13224708000000,13069123200000⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_24 cert20_39
theorem cert20_41 : verify mark20 false (1) 420 ⟨173265247884666470400000000,172428666752176128000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_42 : verify mark20 false (1) 420 ⟨172840225569890457600000000,172854703440018432000000000⟩ 9=true :=
  by decide +kernel
theorem cert20_43 : verify mark20 false (1) 420 ⟨411558817714329600000000,410544444648038400000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_41 cert20_42
theorem cert20_44 : verify mark20 false (1) 420 ⟨411522019245517824000000,410581330941358080000000⟩ 10=true :=
  by decide +kernel
theorem cert20_45 : verify mark20 false (1) 420 ⟨977574597479424000000,977486772971520000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_43 cert20_44
theorem cert20_46 : verify mark20 false (1) 420 ⟨412494939144078336000000,409603844168386560000000⟩ 10=true :=
  by decide +kernel
theorem cert20_47 : verify mark20 false (1) 420 ⟨410583652958615270400000,411519691896058368000000⟩ 9=true :=
  by decide +kernel
theorem cert20_48 : verify mark20 false (1) 420 ⟨979808790228710400000,975247248019968000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_46 cert20_47
theorem cert20_49 : verify mark20 false (1) 420 ⟨2322017257190400000,2327349459456000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_45 cert20_48
theorem cert20_50 : verify mark20 false (1) 420 ⟨413463204343719936000000,408626357395415040000000⟩ 10=true :=
  by decide +kernel
theorem cert20_51 : verify mark20 false (1) 420 ⟨409608477120284467200000,412490284445159424000000⟩ 9=true :=
  by decide +kernel
theorem cert20_52 : verify mark20 false (1) 420 ⟨982119724869427200000,972919898560512000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_50 cert20_51
theorem cert20_53 : verify mark20 false (1) 420 ⟨975252763438894080000,979803248920473600000⟩ 10=true :=
  by decide +kernel
theorem cert20_54 : verify mark20 false (1) 420 ⟨2332864878382080000,2316475948953600000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_52 cert20_53
theorem cert20_55 : verify mark20 false (1) 420 ⟨5515418926080000,5541308236800000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_49 cert20_54
theorem cert20_56 : verify mark20 false (1) 420 ⟨414426814844442624000000,407648870622443520000000⟩ 10=true :=
  by decide +kernel
theorem cert20_57 : verify mark20 false (1) 420 ⟨408633290199337190400000,413456222295341568000000⟩ 9=true :=
  by decide +kernel
theorem cert20_58 : verify mark20 false (1) 420 ⟨984419576893670400000,970592549101056000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_56 cert20_57
theorem cert20_59 : verify mark20 false (1) 420 ⟨972930903011182080000,982108642252953600000⟩ 10=true :=
  by decide +kernel
theorem cert20_60 : verify mark20 false (1) 420 ⟨2338353910126080000,2310934640716800000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_58 cert20_59
theorem cert20_61 : verify mark20 false (1) 420 ⟨975258252470638080000,979797707612236800000⟩ 10=true :=
  by decide +kernel
theorem cert20_62 : verify mark20 false (1) 420 ⟨982114196661726912000,972925400785847040000⟩ 9=true :=
  by decide +kernel
theorem cert20_63 : verify mark20 false (1) 420 ⟨2316489049490112000,2332851684791040000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_61 cert20_62
theorem cert20_64 : verify mark20 false (1) 420 ⟨5554408773312000,5502225335040000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_60 cert20_63
theorem cert20_65 : verify mark20 false (1) 420 ⟨13100536512000,13193591040000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_55 cert20_64
theorem cert20_66 : verify mark20 false (1) 420 ⟨31413312000,31116960000⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert20_40 cert20_65
theorem cert20_67 : verify mark20 false (1) 420 ⟨173669014472917017600000000,172021995368326656000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_68 : verify mark20 false (1) 420 ⟨172434517840453962240000000,173259438293468620800000000⟩ 9=true :=
  by decide +kernel
theorem cert20_69 : verify mark20 false (1) 420 ⟨412522472127306240000000,409576179448396800000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_67 cert20_68
theorem cert20_70 : verify mark20 false (1) 420 ⟨410556053950176960000000,411547290747667200000000⟩ 10=true :=
  by decide +kernel
theorem cert20_71 : verify mark20 false (1) 420 ⟨979874501780160000000,975181379639040000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_69 cert20_70
theorem cert20_72 : verify mark20 false (1) 420 ⟨411531284731101696000000,410572109368028160000000⟩ 10=true :=
  by decide +kernel
theorem cert20_73 : verify mark20 false (1) 420 ⟨411549618253956134400000,410553732089749248000000⟩ 9=true :=
  by decide +kernel
theorem cert20_74 : verify mark20 false (1) 420 ⟨977508885927974400000,977552641352448000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_72 cert20_73
theorem cert20_75 : verify mark20 false (1) 420 ⟨2327506288934400000,2321860427712000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_71 cert20_74
theorem cert20_76 : verify mark20 false (1) 420 ⟨412501871791171008000000,409596927988389120000000⟩ 10=true :=
  by decide +kernel
theorem cert20_77 : verify mark20 false (1) 420 ⟨410576753324127801600000,411526641010246272000000⟩ 9=true :=
  by decide +kernel
theorem cert20_78 : verify mark20 false (1) 420 ⟨979825335738681600000,975230780924736000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_76 cert20_77
theorem cert20_79 : verify mark20 false (1) 420 ⟨977558169871614240000,977503357688860800000⟩ 10=true :=
  by decide +kernel

end A256174Search
