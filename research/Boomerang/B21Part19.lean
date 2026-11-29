import research.Boomerang.B21Part18

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_720 : verify mark21 true (-1) 462 ⟨4463576104357527696,4453725798153822960⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_718 cert21_719
theorem cert21_721 : verify mark21 true (-1) 462 ⟨4444043511999087612,4473216203487730776⟩ 10=true :=
  by decide +kernel
theorem cert21_722 : verify mark21 true (-1) 462 ⟨9682286154735348,9640099130203080⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_720 cert21_721
theorem cert21_723 : verify mark21 true (-1) 462 ⟨20866015433340,21002493874824⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_717 cert21_722
theorem cert21_724 : verify mark21 true (-1) 462 ⟨2053225896008189474880,2062104175049684141376⟩ 10=true :=
  by decide +kernel
theorem cert21_725 : verify mark21 true (-1) 462 ⟨2057650302051938441232,2057689324958513466528⟩ 9=true :=
  by decide +kernel
theorem cert21_726 : verify mark21 true (-1) 462 ⟨4453872997745700144,4463428950323991648⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_724 cert21_725
theorem cert21_727 : verify mark21 true (-1) 462 ⟨4453767621104576544,4463534099369778048⟩ 10=true :=
  by decide +kernel
theorem cert21_728 : verify mark21 true (-1) 462 ⟨9661329219415104,9661101624077904⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_726 cert21_727
theorem cert21_729 : verify mark21 true (-1) 462 ⟨4444064468934407856,4473195200993855952⟩ 10=true :=
  by decide +kernel
theorem cert21_730 : verify mark21 true (-1) 462 ⟨4463555056600719156,4453746709629199752⟩ 9=true :=
  by decide +kernel
theorem cert21_731 : verify mark21 true (-1) 462 ⟨9640144393136796,9682240694791896⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_729 cert21_730
theorem cert21_732 : verify mark21 true (-1) 462 ⟨20957230941108,20911475376792⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_728 cert21_731
theorem cert21_733 : verify mark21 true (-1) 462 ⟨45262933716,45459943452⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_723 cert21_732
theorem cert21_734 : verify mark21 true (-1) 462 ⟨2048713951297014639792,2066587031352302075232⟩ 10=true :=
  by decide +kernel
theorem cert21_735 : verify mark21 true (-1) 462 ⟨2062142903466155952288,2053187083399508800128⟩ 9=true :=
  by decide +kernel
theorem cert21_736 : verify mark21 true (-1) 462 ⟨4444127886146122944,4473132102494160336⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_734 cert21_735
theorem cert21_737 : verify mark21 true (-1) 462 ⟨4463491821129952380,4453809990264075672⟩ 10=true :=
  by decide +kernel
theorem cert21_738 : verify mark21 true (-1) 462 ⟨9640281364207956,9682104117952728⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_736 cert21_737
theorem cert21_739 : verify mark21 true (-1) 462 ⟨4453809625895103936,4463492094382028400⟩ 10=true :=
  by decide +kernel
theorem cert21_740 : verify mark21 true (-1) 462 ⟨4453830902035286772,4463470864194632136⟩ 9=true :=
  by decide +kernel
theorem cert21_741 : verify mark21 true (-1) 462 ⟨9661192346741628,9661238299528200⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_739 cert21_740
theorem cert21_742 : verify mark21 true (-1) 462 ⟨20911771211100,20956935320244⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_738 cert21_741
theorem cert21_743 : verify mark21 true (-1) 462 ⟨4444085516789615004,4473174198499981128⟩ 10=true :=
  by decide +kernel
theorem cert21_744 : verify mark21 true (-1) 462 ⟨4463534008647114324,4453767712024463448⟩ 9=true :=
  by decide +kernel
theorem cert21_745 : verify mark21 true (-1) 462 ⟨9640189852866804,9682195234848444⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_743 cert21_744
theorem cert21_746 : verify mark21 true (-1) 462 ⟨9661283661286951,9661146985409766⟩ 10=true :=
  by decide +kernel
theorem cert21_747 : verify mark21 true (-1) 462 ⟨20911573561493,20957132542962⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_745 cert21_746
theorem cert21_748 : verify mark21 true (-1) 462 ⟨45361758751,45361331862⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_742 cert21_747
theorem cert21_749 : verify mark21 true (-1) 462 ⟨98184701,98398146⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_733 cert21_748
theorem cert21_750 : verify mark21 true (-1) 462 ⟨212983,212982⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert21_708 cert21_749
theorem cert21_751 : verify mark21 true (-1) 462 ⟨461,462⟩ 20=true :=
  join (by decide +kernel) rfl rfl cert21_641 cert21_750
theorem cert21_752 : verify mark21 true (-1) 462 ⟨433427252445724011674056704,443016350951160383613748224⟩ 10=true :=
  by decide +kernel
theorem cert21_753 : verify mark21 true (-1) 462 ⟨442076121162640323767713536,434386162296267648868025856⟩ 9=true :=
  by decide +kernel
theorem cert21_754 : verify mark21 true (-1) 462 ⟨940229788520059846034688,958909850543637193969152⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_752 cert21_753
theorem cert21_755 : verify mark21 true (-1) 462 ⟨956870228571846882289920,942305350967123995805184⟩ 10=true :=
  by decide +kernel
theorem cert21_756 : verify mark21 true (-1) 462 ⟨2039621971790311679232,2075562447064149770496⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_754 cert21_755
theorem cert21_757 : verify mark21 true (-1) 462 ⟨954821621481238111087872,944380913414188145575680⟩ 10=true :=
  by decide +kernel
theorem cert21_758 : verify mark21 true (-1) 462 ⟨942309775457451267539904,956865736012437652528512⟩ 9=true :=
  by decide +kernel
theorem cert21_759 : verify mark21 true (-1) 462 ⟨2071137956736878035776,2044114531199541440640⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_757 cert21_758

end A256174Search
