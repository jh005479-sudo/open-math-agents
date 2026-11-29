import research.Boomerang.B21Part1

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_40 : verify mark21 false (1) 462 ⟨9850442287061376,9724154565432384⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_24 cert21_39
theorem cert21_41 : verify mark21 false (1) 462 ⟨207360419540659368647053243392,206888635894191899147620420608⟩ 10=true :=
  by decide +kernel
theorem cert21_42 : verify mark21 false (1) 462 ⟨207336498683456954320948276992,206912608640455490077469649408⟩ 9=true :=
  by decide +kernel
theorem cert21_43 : verify mark21 false (1) 462 ⟨447862789265055173327856384,447810900203878569583593984⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_41 cert21_42
theorem cert21_44 : verify mark21 false (1) 462 ⟨448778202155398647971873280,446893501602276215385034752⟩ 10=true :=
  by decide +kernel
theorem cert21_45 : verify mark21 false (1) 462 ⟨967301951520078388279296,969287662778957942821632⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_43 cert21_44
theorem cert21_46 : verify mark21 false (1) 462 ⟨449741308056430505762997504,445924213939497257442213120⟩ 10=true :=
  by decide +kernel
theorem cert21_47 : verify mark21 false (1) 462 ⟨446895590788263825705575232,448776104130154537673295744⟩ 9=true :=
  by decide +kernel
theorem cert21_48 : verify mark21 false (1) 462 ⟨971376848766568263362112,965203926275968089701760⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_46 cert21_47
theorem cert21_49 : verify mark21 false (1) 462 ⟨2089185987610320540480,2098025244110298577536⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_45 cert21_48
theorem cert21_50 : verify mark21 false (1) 462 ⟨450700217906974142956966656,444954926276718299499391488⟩ 10=true :=
  by decide +kernel
theorem cert21_51 : verify mark21 false (1) 462 ⟨445928383229112113969447424,449737112005942285165842432⟩ 9=true :=
  by decide +kernel
theorem cert21_52 : verify mark21 false (1) 462 ⟨973456952393814470055936,963105901031857791124224⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_50 cert21_51
theorem cert21_53 : verify mark21 false (1) 462 ⟨965208438494165986376256,971372307586386206438784⟩ 10=true :=
  by decide +kernel
theorem cert21_54 : verify mark21 false (1) 462 ⟨2102537462308195252032,2084644807428263617152⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_52 cert21_53
theorem cert21_55 : verify mark21 false (1) 462 ⟨4512218197896674496,4541180182056923328⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_49 cert21_54
theorem cert21_56 : verify mark21 false (1) 462 ⟨451654931707029559553780736,443985638613939341556569856⟩ 10=true :=
  by decide +kernel
theorem cert21_57 : verify mark21 false (1) 462 ⟨444961166587600038119472960,450693923831241812061234048⟩ 9=true :=
  by decide +kernel
theorem cert21_58 : verify mark21 false (1) 462 ⟨975527973660696562903104,961007875787747492546688⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_56 cert21_57
theorem cert21_59 : verify mark21 false (1) 462 ⟨963114905809464917560128,973447870033450356209280⟩ 10=true :=
  by decide +kernel
theorem cert21_60 : verify mark21 false (1) 462 ⟨2107030021717425013440,2080103627246206693824⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_58 cert21_59
theorem cert21_61 : verify mark21 false (1) 462 ⟨965212931053575216137664,971367766406204149515456⟩ 10=true :=
  by decide +kernel
theorem cert21_62 : verify mark21 false (1) 462 ⟨973452420959062723875504,963110403420661354342176⟩ 9=true :=
  by decide +kernel
theorem cert21_63 : verify mark21 false (1) 462 ⟨2084654552858574360048,2102527632913861795488⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_61 cert21_62
theorem cert21_64 : verify mark21 false (1) 462 ⟨4550925612367666224,4502388803563217952⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_60 cert21_63
theorem cert21_65 : verify mark21 false (1) 462 ⟨9745430310742896,9829394333456544⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_55 cert21_64
theorem cert21_66 : verify mark21 false (1) 462 ⟨21275745310512,21047953604832⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_40 cert21_65
theorem cert21_67 : verify mark21 false (1) 462 ⟨207801518071909441756279053312,206445619543240738764006672384⟩ 10=true :=
  by decide +kernel
theorem cert21_68 : verify mark21 false (1) 462 ⟨206894439166793890510378727424,207354666081556106823889428480⟩ 9=true :=
  by decide +kernel
theorem cert21_69 : verify mark21 false (1) 462 ⟨448819623553151746372055040,446851990353334932389624832⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_67 cert21_68
theorem cert21_70 : verify mark21 false (1) 462 ⟨447821367867302074927674624,447852411452819852579003904⟩ 10=true :=
  by decide +kernel
theorem cert21_71 : verify mark21 false (1) 462 ⟨969377513967142538049792,967212100331893793051136⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_69 cert21_70
theorem cert21_72 : verify mark21 false (1) 462 ⟨448786558315899815328092160,446885199352487958785952768⟩ 10=true :=
  by decide +kernel
theorem cert21_73 : verify mark21 false (1) 462 ⟨447854505141091026694738176,447819274334617373858858496⟩ 9=true :=
  by decide +kernel
theorem cert21_74 : verify mark21 false (1) 462 ⟨969305788603067908785408,967283981282441469233664⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_72 cert21_73
theorem cert21_75 : verify mark21 false (1) 462 ⟨2093688271174115734272,2093532684701068816128⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_71 cert21_74
theorem cert21_76 : verify mark21 false (1) 462 ⟨449747561699128153590877440,445917987252156064992901632⟩ 10=true :=
  by decide +kernel
theorem cert21_77 : verify mark21 false (1) 462 ⟨446889377666118252034439424,448782371250530413190459904⟩ 9=true :=
  by decide +kernel
theorem cert21_78 : verify mark21 false (1) 462 ⟨971390413962187041537792,965190448597740400417536⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_76 cert21_77
theorem cert21_79 : verify mark21 false (1) 462 ⟨967288503266889838550208,969301257147040417294464⟩ 10=true :=
  by decide +kernel

end A256174Search
