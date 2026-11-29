import research.A113918Certificate

/-! Entries are ordered by key. Each triple records the value, the number
of steps in its parent path and its immediate parent. -/
namespace ZeroSplit.BaseFive

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def part1 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1, 8, 4477456⟩ Tree.empty) ⟨2, 0, 2⟩ Tree.empty) ⟨3, 9, 7696⟩ (Tree.node (Tree.node Tree.empty ⟨4, 1, 2⟩ Tree.empty) ⟨6, 3, 16⟩ Tree.empty)) ⟨7, 15, 8826841⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8, 9, 7696⟩ Tree.empty) ⟨9, 10, 3⟩ Tree.empty) ⟨11, 11, 306⟩ (Tree.node (Tree.node Tree.empty ⟨12, 16, 436⟩ Tree.empty) ⟨13, 13, 961⟩ Tree.empty))) ⟨14, 16, 11449⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨16, 2, 4⟩ Tree.empty) ⟨17, 14, 7672⟩ Tree.empty) ⟨18, 20, 532⟩ (Tree.node (Tree.node Tree.empty ⟨19, 13, 223444⟩ Tree.empty) ⟨21, 13, 8586⟩ Tree.empty)) ⟨22, 15, 7123⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨23, 15, 24⟩ Tree.empty) ⟨24, 14, 4718⟩ Tree.empty) ⟨31, 11, 222784⟩ (Tree.node (Tree.node Tree.empty ⟨32, 16, 1841846⟩ Tree.empty) ⟨33, 16, 8031⟩ Tree.empty))))

private def part2 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨36, 4, 6⟩ Tree.empty) ⟨37, 20, 24961⟩ Tree.empty) ⟨38, 14, 69⟩ (Tree.node (Tree.node Tree.empty ⟨39, 16, 43681⟩ Tree.empty) ⟨41, 20, 28024997⟩ Tree.empty)) ⟨42, 19, 9063⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨43, 16, 289⟩ Tree.empty) ⟨44, 17, 166⟩ Tree.empty) ⟨46, 5, 36⟩ (Tree.node (Tree.node Tree.empty ⟨47, 22, 499124⟩ Tree.empty) ⟨48, 25, 2458624⟩ Tree.empty))) ⟨49, 16, 7⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨56, 17, 166⟩ Tree.empty) ⟨57, 22, 4722⟩ Tree.empty) ⟨58, 29, 71639296⟩ (Tree.node (Tree.node Tree.empty ⟨59, 13, 961⟩ Tree.empty) ⟨61, 8, 4477456⟩ Tree.empty)) ⟨62, 17, 885481⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨63, 18, 15521859⟩ Tree.empty) ⟨64, 10, 8⟩ Tree.empty) ⟨66, 23, 44944⟩ (Tree.node (Tree.node Tree.empty ⟨67, 16, 11449⟩ Tree.empty) ⟨68, 18, 12321⟩ Tree.empty))))

private def part3 : Tree :=
  (Tree.node part1 ⟨34, 17, 3013696⟩ part2)

private def part4 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨71, 20, 1486⟩ Tree.empty) ⟨72, 20, 11869⟩ Tree.empty) ⟨73, 16, 130321⟩ (Tree.node (Tree.node Tree.empty ⟨74, 20, 232⟩ Tree.empty) ⟨81, 11, 9⟩ Tree.empty)) ⟨82, 23, 2473⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨83, 25, 20436⟩ Tree.empty) ⟨84, 11, 355216⟩ Tree.empty) ⟨86, 16, 8031⟩ (Tree.node (Tree.node Tree.empty ⟨87, 15, 214369⟩ Tree.empty) ⟨88, 16, 48402087⟩ Tree.empty))) ⟨89, 14, 70342⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨91, 20, 7134241⟩ Tree.empty) ⟨92, 26, 48⟩ Tree.empty) ⟨93, 19, 496⟩ (Tree.node (Tree.node Tree.empty ⟨94, 18, 62⟩ Tree.empty) ⟨96, 16, 436⟩ Tree.empty)) ⟨97, 21, 260181⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨98, 28, 39991⟩ Tree.empty) ⟨99, 22, 177241⟩ Tree.empty) ⟨106, 15, 441⟩ (Tree.node (Tree.node Tree.empty ⟨107, 14, 12172⟩ Tree.empty) ⟨108, 28, 14533⟩ Tree.empty))))

private def part5 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨111, 16, 1841846⟩ Tree.empty) ⟨112, 21, 592⟩ Tree.empty) ⟨113, 18, 3024121⟩ (Tree.node (Tree.node Tree.empty ⟨114, 17, 67⟩ Tree.empty) ⟨116, 19, 14046⟩ Tree.empty)) ⟨117, 13, 121⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨118, 24, 15191⟩ Tree.empty) ⟨119, 16, 122⟩ Tree.empty) ⟨121, 12, 11⟩ (Tree.node (Tree.node Tree.empty ⟨122, 15, 7123⟩ Tree.empty) ⟨123, 12, 124⟩ Tree.empty))) ⟨124, 11, 306⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨156, 22, 2409⟩ Tree.empty) ⟨157, 35, 239060487019561⟩ Tree.empty) ⟨158, 44, 4864609⟩ (Tree.node (Tree.node Tree.empty ⟨159, 32, 27833939⟩ Tree.empty) ⟨161, 30, 4614827056⟩ Tree.empty)) ⟨162, 24, 4804791⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨163, 22, 9572836⟩ Tree.empty) ⟨164, 21, 114831⟩ Tree.empty) ⟨166, 16, 8056⟩ (Tree.node (Tree.node Tree.empty ⟨167, 31, 1616⟩ Tree.empty) ⟨169, 14, 13⟩ Tree.empty))))

private def part6 : Tree :=
  (Tree.node part4 ⟨109, 18, 292681⟩ part5)

private def part7 : Tree :=
  (Tree.node part3 ⟨69, 13, 538⟩ part6)

private def part8 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨172, 48, 466387216⟩ Tree.empty) ⟨173, 133, 24364096⟩ Tree.empty) ⟨181, 24, 894916⟩ (Tree.node (Tree.node Tree.empty ⟨182, 17, 2444⟩ Tree.empty) ⟨183, 32, 26429783⟩ Tree.empty)) ⟨184, 30, 26507361⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨186, 24, 341⟩ Tree.empty) ⟨187, 26, 342⟩ Tree.empty) ⟨188, 29, 8572⟩ (Tree.node (Tree.node Tree.empty ⟨189, 23, 8594⟩ Tree.empty) ⟨191, 39, 27318661⟩ Tree.empty))) ⟨192, 31, 9599656⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨193, 23, 14991⟩ Tree.empty) ⟨194, 21, 7462⟩ Tree.empty) ⟨196, 17, 14⟩ (Tree.node (Tree.node Tree.empty ⟨197, 23, 4809249⟩ Tree.empty) ⟨198, 22, 2458346⟩ Tree.empty)) ⟨199, 19, 61621872⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨206, 20, 44869⟩ Tree.empty) ⟨207, 31, 5620831⟩ Tree.empty) ⟨208, 23, 100807⟩ (Tree.node (Tree.node Tree.empty ⟨209, 14, 7672⟩ Tree.empty) ⟨211, 15, 56169⟩ Tree.empty))))

private def part9 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨213, 17, 73⟩ Tree.empty) ⟨214, 25, 23242491⟩ Tree.empty) ⟨216, 16, 1841846⟩ (Tree.node (Tree.node Tree.empty ⟨217, 33, 9207⟩ Tree.empty) ⟨218, 21, 230781⟩ Tree.empty)) ⟨219, 20, 562⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨221, 22, 4156⟩ Tree.empty) ⟨222, 20, 833⟩ Tree.empty) ⟨223, 28, 36632671⟩ (Tree.node (Tree.node Tree.empty ⟨224, 26, 837⟩ Tree.empty) ⟨231, 38, 1149184⟩ Tree.empty))) ⟨232, 19, 5308686⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨233, 53, 5259363⟩ Tree.empty) ⟨234, 27, 212855608⟩ Tree.empty) ⟨236, 39, 295616⟩ (Tree.node (Tree.node Tree.empty ⟨237, 13, 16777216⟩ Tree.empty) ⟨238, 34, 28056⟩ Tree.empty)) ⟨239, 24, 894916⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨243, 23, 108971⟩ Tree.empty) ⟨244, 37, 3512598436⟩ Tree.empty) ⟨246, 23, 6555239⟩ (Tree.node (Tree.node Tree.empty ⟨247, 46, 24964⟩ Tree.empty) ⟨248, 29, 352836⟩ Tree.empty))))

private def part10 : Tree :=
  (Tree.node part8 ⟨212, 21, 814⟩ part9)

private def part11 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨281, 18, 9216⟩ Tree.empty) ⟨282, 24, 939⟩ Tree.empty) ⟨284, 47, 52681⟩ (Tree.node (Tree.node Tree.empty ⟨286, 23, 494⟩ Tree.empty) ⟨287, 27, 212855608⟩ Tree.empty)) ⟨288, 26, 2965284⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨289, 15, 17⟩ Tree.empty) ⟨291, 9, 7696⟩ Tree.empty) ⟨292, 42, 2083103343616⟩ (Tree.node (Tree.node Tree.empty ⟨293, 33, 76696⟩ Tree.empty) ⟨294, 31, 62362⟩ Tree.empty))) ⟨296, 27, 39214⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨297, 21, 26534⟩ Tree.empty) ⟨298, 26, 4648336⟩ Tree.empty) ⟨299, 26, 4834⟩ (Tree.node (Tree.node Tree.empty ⟨306, 10, 291⟩ Tree.empty) ⟨307, 40, 15186062⟩ Tree.empty)) ⟨308, 31, 1371241⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨309, 32, 347734⟩ Tree.empty) ⟨311, 12, 81⟩ Tree.empty) ⟨312, 27, 26798⟩ (Tree.node (Tree.node Tree.empty ⟨313, 40, 3472711⟩ Tree.empty) ⟨314, 33, 23547561086⟩ Tree.empty))))

private def part12 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨317, 23, 10157⟩ Tree.empty) ⟨318, 22, 5680771796⟩ Tree.empty) ⟨319, 19, 1087⟩ (Tree.node (Tree.node Tree.empty ⟨321, 18, 54111⟩ Tree.empty) ⟨322, 26, 56093⟩ Tree.empty)) ⟨323, 15, 56169⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨324, 21, 18⟩ Tree.empty) ⟨331, 25, 307422⟩ Tree.empty) ⟨332, 31, 226714⟩ (Tree.node (Tree.node Tree.empty ⟨333, 22, 285156⟩ Tree.empty) ⟨334, 18, 14161⟩ Tree.empty))) ⟨336, 29, 5588496⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨337, 23, 459⟩ Tree.empty) ⟨338, 29, 287296⟩ Tree.empty) ⟨339, 22, 2458346⟩ (Tree.node (Tree.node Tree.empty ⟨341, 23, 1596⟩ Tree.empty) ⟨342, 25, 2312⟩ Tree.empty)) ⟨343, 32, 6506186⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨344, 14, 144115188⟩ Tree.empty) ⟨346, 24, 16248961⟩ Tree.empty) ⟨347, 91, 18309337344⟩ (Tree.node Tree.empty ⟨348, 31, 1043⟩ Tree.empty))))

private def part13 : Tree :=
  (Tree.node part11 ⟨316, 25, 2871⟩ part12)

private def part14 : Tree :=
  (Tree.node part10 ⟨249, 24, 724837⟩ part13)

private def part15 : Tree :=
  (Tree.node part7 ⟨171, 19, 5212089⟩ part14)

private def part16 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨356, 14, 59⟩ Tree.empty) ⟨357, 25, 59049⟩ Tree.empty) ⟨358, 27, 23296⟩ (Tree.node (Tree.node Tree.empty ⟨359, 27, 7238⟩ Tree.empty) ⟨361, 14, 19⟩ Tree.empty)) ⟨362, 26, 21913021436⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨363, 58, 3340156⟩ Tree.empty) ⟨364, 34, 26668⟩ Tree.empty) ⟨366, 25, 16711744⟩ (Tree.node (Tree.node Tree.empty ⟨367, 50, 7214596⟩ Tree.empty) ⟨368, 25, 2912418⟩ Tree.empty))) ⟨369, 19, 2088⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨371, 30, 7524049⟩ Tree.empty) ⟨372, 20, 2411⟩ Tree.empty) ⟨373, 25, 60368⟩ (Tree.node (Tree.node Tree.empty ⟨374, 28, 1510931⟩ Tree.empty) ⟨406, 11, 355216⟩ Tree.empty)) ⟨407, 54, 1864091⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨408, 20, 1486⟩ Tree.empty) ⟨409, 22, 4722⟩ Tree.empty) ⟨411, 24, 185831⟩ (Tree.node (Tree.node Tree.empty ⟨412, 25, 16711744⟩ Tree.empty) ⟨414, 31, 2324⟩ Tree.empty))))

private def part17 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨417, 25, 4795224⟩ Tree.empty) ⟨418, 11, 355216⟩ Tree.empty) ⟨419, 21, 2862⟩ (Tree.node (Tree.node Tree.empty ⟨421, 20, 2411⟩ Tree.empty) ⟨424, 23, 27868⟩ Tree.empty)) ⟨431, 18, 15521859⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨432, 39, 148992⟩ Tree.empty) ⟨433, 22, 9554281⟩ Tree.empty) ⟨434, 25, 4795224⟩ (Tree.node (Tree.node Tree.empty ⟨436, 15, 169⟩ Tree.empty) ⟨437, 26, 5843⟩ Tree.empty))) ⟨438, 28, 234⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨439, 28, 186563⟩ Tree.empty) ⟨441, 14, 21⟩ Tree.empty) ⟨443, 16, 8056⟩ (Tree.node (Tree.node Tree.empty ⟨444, 35, 27697⟩ Tree.empty) ⟨446, 27, 7186874⟩ Tree.empty)) ⟨447, 21, 974⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨448, 32, 4669921⟩ Tree.empty) ⟨449, 22, 1107⟩ Tree.empty) ⟨456, 23, 491⟩ (Tree.node (Tree.node Tree.empty ⟨457, 38, 8744⟩ Tree.empty) ⟨458, 32, 15356⟩ Tree.empty))))

private def part18 : Tree :=
  (Tree.node part16 ⟨416, 22, 1821⟩ part17)

private def part19 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨461, 22, 4156⟩ Tree.empty) ⟨462, 15, 8826841⟩ Tree.empty) ⟨463, 13, 538⟩ (Tree.node (Tree.node Tree.empty ⟨464, 21, 592⟩ Tree.empty) ⟨466, 27, 13494⟩ Tree.empty)) ⟨467, 18, 292681⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨468, 37, 151184⟩ Tree.empty) ⟨469, 19, 9063⟩ Tree.empty) ⟨471, 19, 295936⟩ (Tree.node (Tree.node Tree.empty ⟨472, 9, 798⟩ Tree.empty) ⟨473, 30, 42407⟩ Tree.empty))) ⟨474, 24, 82⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨481, 29, 217156⟩ Tree.empty) ⟨482, 29, 8577107⟩ Tree.empty) ⟨483, 26, 1717299⟩ (Tree.node (Tree.node Tree.empty ⟨484, 16, 22⟩ Tree.empty) ⟨486, 20, 9106⟩ Tree.empty)) ⟨488, 47, 247⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨489, 24, 317⟩ Tree.empty) ⟨491, 22, 7671⟩ Tree.empty) ⟨492, 30, 248⟩ (Tree.node (Tree.node Tree.empty ⟨493, 34, 155183⟩ Tree.empty) ⟨494, 22, 11588⟩ Tree.empty))))

private def part20 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨497, 30, 62099⟩ Tree.empty) ⟨498, 82, 558⟩ Tree.empty) ⟨499, 20, 218089⟩ (Tree.node (Tree.node Tree.empty ⟨531, 28, 4878463716⟩ Tree.empty) ⟨532, 19, 13624⟩ Tree.empty)) ⟨533, 24, 9759246⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨534, 20, 266423227914725931⟩ Tree.empty) ⟨536, 27, 13494⟩ Tree.empty) ⟨537, 29, 2489⟩ (Tree.node (Tree.node Tree.empty ⟨538, 12, 1287337⟩ Tree.empty) ⟨539, 29, 221787181⟩ Tree.empty))) ⟨541, 16, 130321⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨543, 37, 1505781⟩ Tree.empty) ⟨544, 17, 213444⟩ Tree.empty) ⟨546, 24, 286⟩ (Tree.node (Tree.node Tree.empty ⟨547, 44, 95027673⟩ Tree.empty) ⟨548, 32, 30599⟩ Tree.empty)) ⟨549, 98, 994618104569⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨556, 21, 368449⟩ Tree.empty) ⟨557, 25, 35556⟩ Tree.empty) ⟨558, 81, 76046⟩ (Tree.node (Tree.node Tree.empty ⟨559, 27, 322⟩ Tree.empty) ⟨561, 21, 2961⟩ Tree.empty))))

private def part21 : Tree :=
  (Tree.node part19 ⟨496, 18, 114⟩ part20)

private def part22 : Tree :=
  (Tree.node part18 ⟨459, 22, 177241⟩ part21)

private def part23 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨563, 36, 13686⟩ Tree.empty) ⟨564, 24, 4673⟩ Tree.empty) ⟨566, 31, 35648286⟩ (Tree.node (Tree.node Tree.empty ⟨568, 27, 240037249⟩ Tree.empty) ⟨569, 19, 61663⟩ Tree.empty)) ⟨571, 24, 273378396736⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨572, 26, 598⟩ Tree.empty) ⟨573, 37, 764086⟩ Tree.empty) ⟨574, 26, 14732⟩ (Tree.node (Tree.node Tree.empty ⟨581, 33, 2741⟩ Tree.empty) ⟨582, 44, 97968⟩ Tree.empty))) ⟨583, 32, 504535054313⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨584, 32, 3557381047⟩ Tree.empty) ⟨586, 22, 285156⟩ Tree.empty) ⟨587, 47, 2888971⟩ (Tree.node (Tree.node Tree.empty ⟨588, 27, 15156⟩ Tree.empty) ⟨589, 24, 15169⟩ Tree.empty)) ⟨591, 21, 2499561⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨592, 20, 4624⟩ Tree.empty) ⟨593, 31, 2496⟩ Tree.empty) ⟨594, 27, 187⟩ (Tree.node (Tree.node Tree.empty ⟨596, 9, 61⟩ Tree.empty) ⟨598, 25, 1910561⟩ Tree.empty))))

private def part24 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨606, 42, 1809⟩ Tree.empty) ⟨607, 19, 616⟩ Tree.empty) ⟨608, 45, 8933611⟩ (Tree.node (Tree.node Tree.empty ⟨609, 28, 617⟩ Tree.empty) ⟨611, 30, 618⟩ Tree.empty)) ⟨612, 35, 18206402844⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨613, 24, 195195547⟩ Tree.empty) ⟨614, 16, 48402087⟩ Tree.empty) ⟨616, 18, 133046⟩ (Tree.node (Tree.node Tree.empty ⟨617, 27, 621⟩ Tree.empty) ⟨618, 29, 1942406⟩ Tree.empty))) ⟨619, 30, 2072⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨621, 26, 623⟩ Tree.empty) ⟨622, 30, 28420324⟩ Tree.empty) ⟨623, 25, 624⟩ (Tree.node (Tree.node Tree.empty ⟨624, 24, 9759246⟩ Tree.empty) ⟨782, 21, 195416⟩ Tree.empty)) ⟨783, 29, 39108⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨786, 18, 7744⟩ Tree.empty) ⟨787, 67, 196031⟩ Tree.empty) ⟨789, 45, 74297⟩ (Tree.node (Tree.node Tree.empty ⟨791, 35, 614201239⟩ Tree.empty) ⟨792, 34, 614554124⟩ Tree.empty))))

private def part25 : Tree :=
  (Tree.node part23 ⟨599, 30, 28420324⟩ part24)

private def part26 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨794, 23, 1952487⟩ Tree.empty) ⟨797, 29, 961234⟩ Tree.empty) ⟨798, 8, 4477456⟩ (Tree.node (Tree.node Tree.empty ⟨806, 35, 7936⟩ Tree.empty) ⟨811, 22, 919⟩ Tree.empty)) ⟨813, 26, 1594⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨814, 20, 319⟩ Tree.empty) ⟨817, 23, 998711⟩ Tree.empty) ⟨818, 32, 1756096⟩ (Tree.node (Tree.node Tree.empty ⟨819, 26, 4999696⟩ Tree.empty) ⟨822, 54, 3305586⟩ Tree.empty))) ⟨824, 31, 5620831⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨831, 22, 8058⟩ Tree.empty) ⟨832, 38, 5039356⟩ Tree.empty) ⟨833, 19, 5212089⟩ (Tree.node (Tree.node Tree.empty ⟨836, 19, 281⟩ Tree.empty) ⟨837, 25, 14080670244⟩ Tree.empty)) ⟨841, 20, 187471⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨843, 31, 18941684⟩ Tree.empty) ⟨844, 44, 3062⟩ Tree.empty) ⟨846, 53, 4189⟩ (Tree.node (Tree.node Tree.empty ⟨849, 32, 332⟩ Tree.empty) ⟨856, 24, 15191⟩ Tree.empty))))

private def part27 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨861, 24, 1761481⟩ Tree.empty) ⟨864, 47, 183574317⟩ Tree.empty) ⟨867, 41, 42336471⟩ (Tree.node (Tree.node Tree.empty ⟨906, 31, 231039⟩ Tree.empty) ⟨907, 33, 8418⟩ Tree.empty)) ⟨908, 68, 27961⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨912, 94, 7423⟩ Tree.empty) ⟨914, 38, 35946⟩ Tree.empty) ⟨918, 75, 8469⟩ (Tree.node (Tree.node Tree.empty ⟨919, 21, 8474⟩ Tree.empty) ⟨922, 22, 42436⟩ Tree.empty))) ⟨924, 60, 7180871⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨931, 28, 54084⟩ Tree.empty) ⟨933, 17, 213444⟩ Tree.empty) ⟨934, 42, 42711⟩ (Tree.node (Tree.node Tree.empty ⟨936, 36, 254294⟩ Tree.empty) ⟨937, 25, 26739241⟩ Tree.empty)) ⟨939, 23, 624621⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨941, 15, 214369⟩ Tree.empty) ⟨943, 64, 134119561⟩ Tree.empty) ⟨946, 22, 42986⟩ (Tree.node Tree.empty ⟨947, 62, 71706⟩ Tree.empty))))

private def part28 : Tree :=
  (Tree.node part26 ⟨857, 113, 8548⟩ part27)

private def part29 : Tree :=
  (Tree.node part25 ⟨793, 32, 4919982⟩ part28)

private def part30 : Tree :=
  (Tree.node part22 ⟨562, 19, 139314⟩ part29)

private def part31 : Tree :=
  (Tree.node part15 ⟨349, 31, 1043⟩ part30)

private def part32 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨961, 12, 31⟩ Tree.empty) ⟨962, 36, 383708⟩ Tree.empty) ⟨963, 36, 8674⟩ (Tree.node (Tree.node Tree.empty ⟨964, 25, 11158⟩ Tree.empty) ⟨966, 39, 8902844⟩ Tree.empty)) ⟨968, 54, 217421⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨969, 49, 2937⟩ Tree.empty) ⟨971, 32, 6506186⟩ Tree.empty) ⟨973, 27, 8719⟩ (Tree.node (Tree.node Tree.empty ⟨974, 20, 218089⟩ Tree.empty) ⟨982, 59, 208902792⟩ Tree.empty))) ⟨983, 46, 4531155221⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨987, 87, 2629573⟩ Tree.empty) ⟨989, 41, 357317⟩ Tree.empty) ⟨991, 45, 2921⟩ (Tree.node (Tree.node Tree.empty ⟨993, 27, 19696⟩ Tree.empty) ⟨996, 33, 12231⟩ Tree.empty)) ⟨998, 52, 3949⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1031, 26, 35664784⟩ Tree.empty) ⟨1032, 43, 1796⟩ Tree.empty) ⟨1034, 37, 1123532⟩ (Tree.node (Tree.node Tree.empty ⟨1036, 34, 8997⟩ Tree.empty) ⟨1038, 51, 133642156041⟩ Tree.empty))))

private def part33 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1044, 54, 5362⟩ Tree.empty) ⟨1046, 46, 1579216606⟩ Tree.empty) ⟨1047, 24, 101124⟩ (Tree.node (Tree.node Tree.empty ⟨1056, 16, 1444⟩ Tree.empty) ⟨1058, 46, 227296⟩ Tree.empty)) ⟨1059, 54, 9096⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1061, 22, 1821⟩ Tree.empty) ⟨1069, 25, 20436⟩ Tree.empty) ⟨1072, 36, 102319⟩ (Tree.node (Tree.node Tree.empty ⟨1073, 31, 8352846⟩ Tree.empty) ⟨1074, 40, 2819⟩ Tree.empty))) ⟨1081, 55, 822⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1082, 52, 69998⟩ Tree.empty) ⟨1086, 18, 46656⟩ Tree.empty) ⟨1087, 18, 9216⟩ (Tree.node (Tree.node Tree.empty ⟨1088, 18, 103084⟩ Tree.empty) ⟨1089, 17, 33⟩ Tree.empty)) ⟨1094, 18, 1849⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1096, 37, 936⟩ Tree.empty) ⟨1106, 31, 9296⟩ Tree.empty) ⟨1107, 21, 372⟩ (Tree.node (Tree.node Tree.empty ⟨1113, 26, 373⟩ Tree.empty) ⟨1114, 29, 13038541⟩ Tree.empty))))

private def part34 : Tree :=
  (Tree.node part32 ⟨1043, 30, 4037⟩ part33)

private def part35 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1118, 40, 46733⟩ Tree.empty) ⟨1119, 29, 374⟩ Tree.empty) ⟨1122, 40, 234082⟩ (Tree.node (Tree.node Tree.empty ⟨1123, 42, 41552738⟩ Tree.empty) ⟨1124, 44, 4191⟩ Tree.empty)) ⟨1156, 18, 34⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1158, 44, 213711⟩ Tree.empty) ⟨1159, 25, 5597956⟩ Tree.empty) ⟨1164, 29, 71639296⟩ (Tree.node (Tree.node Tree.empty ⟨1166, 26, 87460321⟩ Tree.empty) ⟨1169, 53, 44784⟩ Tree.empty))) ⟨1171, 29, 894488464⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1173, 53, 107031⟩ Tree.empty) ⟨1181, 23, 416⟩ Tree.empty) ⟨1182, 33, 9128388344⟩ (Tree.node (Tree.node Tree.empty ⟨1186, 25, 861⟩ Tree.empty) ⟨1191, 35, 3808955502493696⟩ Tree.empty)) ⟨1196, 28, 7041⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1197, 134, 173⟩ Tree.empty) ⟨1211, 20, 469⟩ Tree.empty) ⟨1216, 48, 4791721⟩ (Tree.node (Tree.node Tree.empty ⟨1222, 21, 195416⟩ Tree.empty) ⟨1224, 36, 151185117319⟩ Tree.empty))))

private def part36 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1236, 33, 371532⟩ Tree.empty) ⟨1237, 61, 8624⟩ Tree.empty) ⟨1241, 25, 546⟩ (Tree.node (Tree.node Tree.empty ⟨1407, 34, 586121⟩ Tree.empty) ⟨1408, 19, 1311056⟩ Tree.empty)) ⟨1409, 38, 139833⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1411, 51, 305869⟩ Tree.empty) ⟨1416, 34, 1696⟩ Tree.empty) ⟨1417, 74, 1084314⟩ (Tree.node (Tree.node Tree.empty ⟨1418, 46, 3016373359⟩ Tree.empty) ⟨1421, 33, 16166556⟩ Tree.empty))) ⟨1422, 21, 260181⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1423, 33, 23547561086⟩ Tree.empty) ⟨1431, 26, 112741677956⟩ Tree.empty) ⟨1432, 30, 62099⟩ (Tree.node (Tree.node Tree.empty ⟨1436, 21, 13456⟩ Tree.empty) ⟨1437, 27, 10596⟩ Tree.empty)) ⟨1441, 64, 134119561⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1444, 15, 38⟩ Tree.empty) ⟨1456, 23, 5271616⟩ Tree.empty) ⟨1461, 44, 45906⟩ (Tree.node (Tree.node Tree.empty ⟨1462, 35, 271686⟩ Tree.empty) ⟨1466, 65, 1846⟩ Tree.empty))))

private def part37 : Tree :=
  (Tree.node part35 ⟨1233, 23, 6555239⟩ part36)

private def part38 : Tree :=
  (Tree.node part34 ⟨1117, 41, 6847657⟩ part37)

private def part39 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1471, 23, 811⟩ Tree.empty) ⟨1472, 40, 4796⟩ Tree.empty) ⟨1473, 49, 74960964⟩ (Tree.node (Tree.node Tree.empty ⟨1481, 92, 57691⟩ Tree.empty) ⟨1483, 73, 1755806⟩ Tree.empty)) ⟨1486, 19, 431⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1488, 17, 3013696⟩ Tree.empty) ⟨1491, 25, 269834⟩ Tree.empty) ⟨1492, 32, 22915020531⟩ (Tree.node (Tree.node Tree.empty ⟨1493, 40, 966⟩ Tree.empty) ⟨1496, 28, 70239⟩ Tree.empty))) ⟨1498, 57, 75597794⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1499, 18, 54111⟩ Tree.empty) ⟨1531, 55, 21361050796⟩ Tree.empty) ⟨1533, 22, 855036081⟩ (Tree.node (Tree.node Tree.empty ⟨1534, 53, 6097⟩ Tree.empty) ⟨1538, 41, 10962⟩ Tree.empty)) ⟨1541, 38, 171449944⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1544, 61, 54349⟩ Tree.empty) ⟨1546, 32, 39536⟩ Tree.empty) ⟨1548, 50, 54989⟩ (Tree.node (Tree.node Tree.empty ⟨1556, 32, 4931⟩ Tree.empty) ⟨1558, 66, 123356⟩ Tree.empty))))

private def part40 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1564, 21, 214742⟩ Tree.empty) ⟨1566, 50, 386466734⟩ Tree.empty) ⟨1567, 45, 2213⟩ (Tree.node (Tree.node Tree.empty ⟨1568, 23, 198⟩ Tree.empty) ⟨1581, 19, 11114⟩ Tree.empty)) ⟨1582, 29, 55589⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1583, 41, 24868⟩ Tree.empty) ⟨1584, 20, 199⟩ Tree.empty) ⟨1591, 31, 5346⟩ (Tree.node (Tree.node Tree.empty ⟨1594, 25, 2312⟩ Tree.empty) ⟨1596, 22, 42436⟩ Tree.empty))) ⟨1598, 23, 624621⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1607, 64, 61544⟩ Tree.empty) ⟨1608, 21, 22932839⟩ Tree.empty) ⟨1612, 31, 2832489⟩ (Tree.node (Tree.node Tree.empty ⟨1616, 30, 8926671⟩ Tree.empty) ⟨1624, 45, 1117693⟩ Tree.empty)) ⟨1656, 27, 2716⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1657, 32, 207724⟩ Tree.empty) ⟨1661, 77, 232015542⟩ Tree.empty) ⟨1666, 91, 5574321⟩ (Tree.node (Tree.node Tree.empty ⟨1667, 50, 57063⟩ Tree.empty) ⟨1671, 26, 28036⟩ Tree.empty))))

private def part41 : Tree :=
  (Tree.node part39 ⟨1559, 33, 10572⟩ part40)

private def part42 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1674, 28, 993⟩ Tree.empty) ⟨1681, 21, 41⟩ Tree.empty) ⟨1683, 29, 286681⟩ (Tree.node (Tree.node Tree.empty ⟨1684, 32, 29278921⟩ Tree.empty) ⟨1689, 36, 57438⟩ Tree.empty)) ⟨1691, 40, 11494⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1696, 33, 24133598⟩ Tree.empty) ⟨1706, 49, 2309⟩ Tree.empty) ⟨1709, 22, 2311⟩ (Tree.node (Tree.node Tree.empty ⟨1711, 43, 1469⟩ Tree.empty) ⟨1718, 22, 80959109⟩ Tree.empty))) ⟨1722, 24, 23396569⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1731, 33, 309⟩ Tree.empty) ⟨1736, 15, 356⟩ Tree.empty) ⟨1738, 32, 44973⟩ (Tree.node (Tree.node Tree.empty ⟨1739, 16, 130321⟩ Tree.empty) ⟨1742, 55, 36457444⟩ Tree.empty)) ⟨1748, 32, 11686⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1749, 50, 913269913⟩ Tree.empty) ⟨1781, 82, 3412849664⟩ Tree.empty) ⟨1782, 47, 52230164977936⟩ (Tree.node (Tree.node Tree.empty ⟨1784, 41, 11806⟩ Tree.empty) ⟨1786, 20, 2129384296081⟩ Tree.empty))))

private def part43 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1788, 33, 11819⟩ Tree.empty) ⟨1793, 45, 11836⟩ Tree.empty) ⟨1794, 53, 132364⟩ (Tree.node (Tree.node Tree.empty ⟨1796, 42, 11846⟩ Tree.empty) ⟨1799, 32, 14699⟩ Tree.empty)) ⟨1807, 24, 26569⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1809, 41, 999072⟩ Tree.empty) ⟨1811, 30, 257749⟩ Tree.empty) ⟨1821, 21, 486⟩ (Tree.node (Tree.node Tree.empty ⟨1831, 43, 26744⟩ Tree.empty) ⟨1836, 26, 3347661⟩ Tree.empty))) ⟨1839, 29, 2912411⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1841, 30, 16760836⟩ Tree.empty) ⟨1842, 32, 1073⟩ Tree.empty) ⟨1844, 43, 68319⟩ (Tree.node (Tree.node Tree.empty ⟨1846, 64, 3514948369⟩ Tree.empty) ⟨1849, 17, 43⟩ Tree.empty)) ⟨1857, 22, 2409⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1863, 41, 11618899681⟩ Tree.empty) ⟨1864, 43, 1576070944⟩ Tree.empty) ⟨1866, 27, 2421⟩ (Tree.node Tree.empty ⟨1873, 43, 676237⟩ Tree.empty))))

private def part44 : Tree :=
  (Tree.node part42 ⟨1787, 28, 139452481⟩ part43)

private def part45 : Tree :=
  (Tree.node part41 ⟨1673, 50, 11433⟩ part44)

private def part46 : Tree :=
  (Tree.node part38 ⟨1469, 42, 36123⟩ part45)

private def part47 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2031, 25, 3034⟩ Tree.empty) ⟨2033, 29, 183292⟩ Tree.empty) ⟨2041, 33, 309094⟩ (Tree.node (Tree.node Tree.empty ⟨2044, 33, 9128388344⟩ Tree.empty) ⟨2046, 45, 5613⟩ Tree.empty)) ⟨2048, 52, 285961⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2064, 36, 12866731⟩ Tree.empty) ⟨2069, 32, 424817336⟩ Tree.empty) ⟨2072, 29, 1514221⟩ (Tree.node (Tree.node Tree.empty ⟨2073, 31, 35648286⟩ Tree.empty) ⟨2074, 35, 8346⟩ Tree.empty))) ⟨2081, 31, 1616⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2084, 25, 15172⟩ Tree.empty) ⟨2086, 26, 14366⟩ Tree.empty) ⟨2088, 18, 1488⟩ (Tree.node (Tree.node Tree.empty ⟨2089, 31, 26467⟩ Tree.empty) ⟨2096, 26, 21913021436⟩ Tree.empty)) ⟨2107, 97, 3458112⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2111, 24, 40231⟩ Tree.empty) ⟨2116, 6, 46⟩ Tree.empty) ⟨2119, 36, 22834⟩ (Tree.node (Tree.node Tree.empty ⟨2156, 24, 195195547⟩ Tree.empty) ⟨2159, 58, 408742972⟩ Tree.empty))))

private def part48 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2162, 82, 43417⟩ Tree.empty) ⟨2169, 39, 145541⟩ Tree.empty) ⟨2171, 34, 2339⟩ (Tree.node (Tree.node Tree.empty ⟨2181, 19, 334⟩ Tree.empty) ⟨2182, 73, 3498943⟩ Tree.empty)) ⟨2186, 33, 1856609686274221⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2189, 46, 288546⟩ Tree.empty) ⟨2193, 21, 7462⟩ Tree.empty) ⟨2197, 134, 29296⟩ (Tree.node (Tree.node Tree.empty ⟨2199, 26, 732736⟩ Tree.empty) ⟨2206, 48, 4665456⟩ Tree.empty))) ⟨2207, 27, 933119⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2209, 23, 47⟩ Tree.empty) ⟨2211, 27, 2469⟩ Tree.empty) ⟨2212, 68, 7466⟩ (Tree.node (Tree.node Tree.empty ⟨2213, 44, 198361⟩ Tree.empty) ⟨2216, 45, 7221⟩ Tree.empty)) ⟨2219, 33, 114341⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2221, 22, 561⟩ Tree.empty) ⟨2236, 24, 33168106⟩ Tree.empty) ⟨2238, 135, 52491⟩ (Tree.node (Tree.node Tree.empty ⟨2239, 33, 183⟩ Tree.empty) ⟨2243, 21, 29339⟩ Tree.empty))))

private def part49 : Tree :=
  (Tree.node part47 ⟨2161, 30, 1119⟩ part48)

private def part50 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2246, 30, 4864⟩ Tree.empty) ⟨2283, 17, 29863⟩ Tree.empty) ⟨2288, 59, 208902792⟩ (Tree.node (Tree.node Tree.empty ⟨2291, 17, 3013696⟩ Tree.empty) ⟨2296, 21, 1786⟩ Tree.empty)) ⟨2306, 47, 83982301209⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2309, 48, 882322⟩ Tree.empty) ⟨2311, 21, 114831⟩ Tree.empty) ⟨2312, 24, 23396569⟩ (Tree.node (Tree.node Tree.empty ⟨2314, 45, 6901711⟩ Tree.empty) ⟨2318, 54, 355806⟩ Tree.empty))) ⟨2319, 69, 2212⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2323, 53, 1779098⟩ Tree.empty) ⟨2324, 30, 539⟩ Tree.empty) ⟨2331, 29, 46741⟩ (Tree.node (Tree.node Tree.empty ⟨2332, 36, 1558418041⟩ Tree.empty) ⟨2333, 49, 123061⟩ Tree.empty)) ⟨2334, 45, 547⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2336, 34, 2719⟩ Tree.empty) ⟨2339, 33, 1842⟩ Tree.empty) ⟨2341, 55, 17530969⟩ (Tree.node (Tree.node Tree.empty ⟨2343, 49, 17543442169964⟩ Tree.empty) ⟨2344, 22, 8457749⟩ Tree.empty))))

private def part51 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2356, 45, 4684⟩ Tree.empty) ⟨2357, 29, 4870849⟩ Tree.empty) ⟨2358, 33, 42415558⟩ (Tree.node (Tree.node Tree.empty ⟨2359, 35, 151784⟩ Tree.empty) ⟨2361, 89, 45981⟩ Tree.empty)) ⟨2364, 27, 29683⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2366, 23, 28921⟩ Tree.empty) ⟨2369, 38, 269924⟩ Tree.empty) ⟨2371, 30, 914936⟩ (Tree.node (Tree.node Tree.empty ⟨2406, 50, 62049⟩ Tree.empty) ⟨2407, 29, 14242⟩ Tree.empty))) ⟨2409, 21, 222⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2411, 19, 45369⟩ Tree.empty) ⟨2413, 30, 90071823286⟩ Tree.empty) ⟨2416, 48, 222546724⟩ (Tree.node (Tree.node Tree.empty ⟨2419, 58, 8592207⟩ Tree.empty) ⟨2421, 26, 21536⟩ Tree.empty)) ⟨2431, 29, 13038541⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2436, 32, 2081⟩ Tree.empty) ⟨2437, 43, 6171⟩ Tree.empty) ⟨2438, 35, 226848⟩ (Tree.node Tree.empty ⟨2444, 16, 48402087⟩ Tree.empty))))

private def part52 : Tree :=
  (Tree.node part50 ⟨2349, 58, 151461⟩ part51)

private def part53 : Tree :=
  (Tree.node part49 ⟨2244, 39, 5449162⟩ part52)

private def part54 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2449, 25, 269834⟩ Tree.empty) ⟨2456, 36, 14616⟩ Tree.empty) ⟨2459, 25, 1047⟩ (Tree.node (Tree.node Tree.empty ⟨2461, 27, 2969⟩ Tree.empty) ⟨2464, 26, 1241⟩ Tree.empty)) ⟨2466, 29, 1514221⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2467, 29, 776106⟩ Tree.empty) ⟨2469, 26, 46132166656⟩ Tree.empty) ⟨2471, 39, 1664546⟩ (Tree.node (Tree.node Tree.empty ⟨2473, 22, 556⟩ Tree.empty) ⟨2474, 35, 2648409⟩ Tree.empty))) ⟨2484, 28, 13931⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2487, 29, 2484⟩ Tree.empty) ⟨2489, 28, 2789⟩ Tree.empty) ⟨2491, 42, 27941796⟩ (Tree.node (Tree.node Tree.empty ⟨2493, 27, 69781⟩ Tree.empty) ⟨2494, 26, 3901666⟩ Tree.empty)) ⟨2496, 30, 55989⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2499, 34, 781124⟩ Tree.empty) ⟨2656, 41, 69909⟩ Tree.empty) ⟨2659, 66, 194972⟩ (Tree.node (Tree.node Tree.empty ⟨2661, 40, 11494⟩ Tree.empty) ⟨2662, 34, 148372⟩ Tree.empty))))

private def part55 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2671, 18, 14161⟩ Tree.empty) ⟨2682, 45, 6901711⟩ Tree.empty) ⟨2686, 48, 4669⟩ (Tree.node (Tree.node Tree.empty ⟨2688, 33, 36866⟩ Tree.empty) ⟨2692, 26, 63856081⟩ Tree.empty)) ⟨2694, 55, 14337⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2696, 36, 45036709041⟩ Tree.empty) ⟨2706, 57, 23034⟩ Tree.empty) ⟨2707, 22, 5680771796⟩ (Tree.node (Tree.node Tree.empty ⟨2711, 77, 12156⟩ Tree.empty) ⟨2714, 52, 120214167908⟩ Tree.empty))) ⟨2716, 26, 5596⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2717, 52, 72847⟩ Tree.empty) ⟨2719, 33, 583⟩ Tree.empty) ⟨2721, 40, 20439⟩ (Tree.node (Tree.node Tree.empty ⟨2722, 30, 5444⟩ Tree.empty) ⟨2724, 19, 14043⟩ Tree.empty)) ⟨2732, 46, 1826209⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2736, 34, 2835856⟩ Tree.empty) ⟨2737, 23, 4809249⟩ Tree.empty) ⟨2741, 32, 177731⟩ (Tree.node (Tree.node Tree.empty ⟨2743, 28, 257668⟩ Tree.empty) ⟨2747, 23, 586⟩ Tree.empty))))

private def part56 : Tree :=
  (Tree.node part54 ⟨2669, 40, 46667714⟩ part55)

private def part57 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2784, 45, 9289⟩ Tree.empty) ⟨2786, 39, 2369⟩ Tree.empty) ⟨2789, 27, 212855608⟩ (Tree.node (Tree.node Tree.empty ⟨2791, 37, 2696⟩ Tree.empty) ⟨2792, 29, 8577107⟩ Tree.empty)) ⟨2796, 41, 2956⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2798, 25, 2957⟩ Tree.empty) ⟨2806, 44, 42166⟩ Tree.empty) ⟨2811, 30, 231551239⟩ (Tree.node (Tree.node Tree.empty ⟨2813, 32, 593⟩ Tree.empty) ⟨2816, 36, 189022711⟩ Tree.empty))) ⟨2818, 29, 696624⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2819, 39, 7663⟩ Tree.empty) ⟨2821, 37, 58486⟩ Tree.empty) ⟨2822, 35, 10349⟩ (Tree.node (Tree.node Tree.empty ⟨2831, 49, 14872⟩ Tree.empty) ⟨2832, 30, 371863⟩ Tree.empty)) ⟨2834, 66, 1842484107⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2838, 38, 75607950961⟩ Tree.empty) ⟨2839, 25, 533⟩ Tree.empty) ⟨2841, 31, 8352846⟩ (Tree.node (Tree.node Tree.empty ⟨2846, 32, 896186⟩ Tree.empty) ⟨2847, 49, 14914⟩ Tree.empty))))

private def part58 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2849, 12, 418⟩ Tree.empty) ⟨2856, 44, 1558294⟩ Tree.empty) ⟨2857, 30, 2988⟩ (Tree.node (Tree.node Tree.empty ⟨2858, 40, 74713⟩ Tree.empty) ⟨2861, 69, 198106⟩ Tree.empty)) ⟨2862, 20, 115434⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2863, 23, 14956⟩ Tree.empty) ⟨2864, 20, 74793⟩ Tree.empty) ⟨2866, 46, 227296⟩ (Tree.node (Tree.node Tree.empty ⟨2867, 45, 74831⟩ Tree.empty) ⟨2871, 24, 9759246⟩ Tree.empty))) ⟨2872, 34, 1423⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2873, 37, 374544⟩ Tree.empty) ⟨2916, 37, 140571⟩ Tree.empty) ⟨2917, 42, 27941796⟩ (Tree.node (Tree.node Tree.empty ⟨2919, 130, 41926556⟩ Tree.empty) ⟨2921, 44, 357457⟩ Tree.empty)) ⟨2936, 25, 5597956⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2937, 48, 622129716⟩ Tree.empty) ⟨2938, 36, 1214601471⟩ Tree.empty) ⟨2941, 41, 601046⟩ (Tree.node Tree.empty ⟨2944, 119, 357788⟩ Tree.empty))))

private def part59 : Tree :=
  (Tree.node part57 ⟨2848, 37, 35948⟩ part58)

private def part60 : Tree :=
  (Tree.node part56 ⟨2781, 31, 1039908⟩ part59)

private def part61 : Tree :=
  (Tree.node part53 ⟨2448, 51, 773111⟩ part60)

private def part62 : Tree :=
  (Tree.node part46 ⟨1874, 17, 484⟩ part61)

private def part63 : Tree :=
  (Tree.node part31 ⟨948, 35, 8606⟩ part62)

private def part64 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2956, 40, 495491⟩ Tree.empty) ⟨2957, 24, 43744⟩ Tree.empty) ⟨2961, 20, 3969⟩ (Tree.node (Tree.node Tree.empty ⟨2963, 37, 3043⟩ Tree.empty) ⟨2964, 33, 26217⟩ Tree.empty)) ⟨2967, 29, 609⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2969, 26, 937⟩ Tree.empty) ⟨2971, 13, 311⟩ Tree.empty) ⟨2981, 35, 759059⟩ (Tree.node (Tree.node Tree.empty ⟨2986, 46, 1579216606⟩ Tree.empty) ⟨2988, 29, 51719⟩ Tree.empty))) ⟨2989, 27, 4914713⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2991, 32, 296421⟩ Tree.empty) ⟨2992, 112, 15289⟩ Tree.empty) ⟨2994, 29, 382359⟩ (Tree.node (Tree.node Tree.empty ⟨2996, 33, 2069⟩ Tree.empty) ⟨2999, 30, 8443⟩ Tree.empty)) ⟨3031, 30, 2466⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨3034, 24, 14790624⟩ Tree.empty) ⟨3039, 31, 8574⟩ Tree.empty) ⟨3043, 36, 15419⟩ (Tree.node (Tree.node Tree.empty ⟨3046, 31, 8964036⟩ Tree.empty) ⟨3049, 30, 48232296⟩ Tree.empty))))

private def part65 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨3058, 92, 703032⟩ Tree.empty) ⟨3061, 23, 831⟩ Tree.empty) ⟨3062, 43, 386669⟩ (Tree.node (Tree.node Tree.empty ⟨3068, 38, 77411⟩ Tree.empty) ⟨3069, 33, 20413⟩ Tree.empty)) ⟨3071, 72, 6050661796⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨3074, 24, 2863⟩ Tree.empty) ⟨3081, 35, 10241⟩ Tree.empty) ⟨3086, 42, 97969⟩ (Tree.node (Tree.node Tree.empty ⟨3087, 30, 7524049⟩ Tree.empty) ⟨3089, 24, 3107⟩ Tree.empty))) ⟨3091, 20, 471⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨3093, 30, 3109⟩ Tree.empty) ⟨3094, 20, 7806⟩ Tree.empty) ⟨3098, 30, 151931233711⟩ (Tree.node (Tree.node Tree.empty ⟨3107, 23, 3116⟩ Tree.empty) ⟨3109, 29, 3117⟩ Tree.empty)) ⟨3113, 36, 3119⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨3116, 22, 5680771796⟩ Tree.empty) ⟨3117, 28, 3121⟩ Tree.empty) ⟨3119, 35, 9756246⟩ (Tree.node (Tree.node Tree.empty ⟨3121, 27, 3123⟩ Tree.empty) ⟨3123, 26, 112741677956⟩ Tree.empty))))

private def part66 : Tree :=
  (Tree.node part64 ⟨3056, 38, 2916⟩ part65)

private def part67 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨3909, 42, 12472⟩ Tree.empty) ⟨3911, 39, 310869⟩ Tree.empty) ⟨3913, 36, 977409⟩ (Tree.node (Tree.node Tree.empty ⟨3919, 45, 11862⟩ Tree.empty) ⟨3936, 46, 26522794⟩ Tree.empty)) ⟨3949, 51, 3354196413⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨3966, 63, 9346⟩ Tree.empty) ⟨3969, 19, 63⟩ Tree.empty) ⟨3972, 33, 42849⟩ (Tree.node (Tree.node Tree.empty ⟨3986, 41, 36481⟩ Tree.empty) ⟨4031, 22, 140351409⟩ Tree.empty))) ⟨4036, 53, 39706⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4037, 29, 39711⟩ Tree.empty) ⟨4056, 29, 7961⟩ Tree.empty) ⟨4058, 49, 199074⟩ (Tree.node (Tree.node Tree.empty ⟨4074, 43, 302682⟩ Tree.empty) ⟨4088, 23, 199809⟩ Tree.empty)) ⟨4089, 28, 682459⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4094, 28, 39991⟩ Tree.empty) ⟨4096, 11, 64⟩ Tree.empty) ⟨4156, 21, 841⟩ (Tree.node (Tree.node Tree.empty ⟨4157, 49, 40297⟩ Tree.empty) ⟨4172, 38, 343114⟩ Tree.empty))))

private def part68 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4186, 24, 25273586⟩ Tree.empty) ⟨4187, 53, 202211⟩ Tree.empty) ⟨4189, 52, 145242⟩ (Tree.node (Tree.node Tree.empty ⟨4191, 43, 9878336482961⟩ Tree.empty) ⟨4199, 22, 324⟩ Tree.empty)) ⟨4219, 73, 15312⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4236, 48, 45874717317⟩ Tree.empty) ⟨4244, 28, 287⟩ Tree.empty) ⟨4294, 50, 5237⟩ (Tree.node (Tree.node Tree.empty ⟨4323, 29, 961234⟩ Tree.empty) ⟨4324, 65, 1607⟩ Tree.empty))) ⟨4344, 40, 265187⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4356, 24, 66⟩ Tree.empty) ⟨4531, 21, 42071⟩ Tree.empty) ⟨4542, 33, 5265214⟩ (Tree.node (Tree.node Tree.empty ⟨4562, 30, 8443⟩ Tree.empty) ⟨4568, 61, 26401233⟩ Tree.empty)) ⟨4572, 75, 73624⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4583, 34, 1057788⟩ Tree.empty) ⟨4596, 58, 10186⟩ Tree.empty) ⟨4612, 35, 8489⟩ (Tree.node (Tree.node Tree.empty ⟨4624, 19, 68⟩ Tree.empty) ⟨4661, 41, 8534⟩ Tree.empty))))

private def part69 : Tree :=
  (Tree.node part67 ⟨4173, 16, 323⟩ part68)

private def part70 : Tree :=
  (Tree.node part66 ⟨3124, 44, 73932⟩ part69)

private def part71 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4673, 23, 1709⟩ Tree.empty) ⟨4684, 44, 1711⟩ Tree.empty) ⟨4687, 37, 213944⟩ (Tree.node (Tree.node Tree.empty ⟨4694, 24, 724837⟩ Tree.empty) ⟨4718, 13, 8586⟩ Tree.empty)) ⟨4722, 21, 214742⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4741, 42, 8607⟩ Tree.empty) ⟨4746, 25, 489⟩ Tree.empty) ⟨4748, 41, 3364603057⟩ (Tree.node (Tree.node Tree.empty ⟨4794, 34, 1731⟩ Tree.empty) ⟨4796, 39, 27318661⟩ Tree.empty))) ⟨4811, 37, 374544⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4819, 27, 288⟩ Tree.empty) ⟨4833, 33, 1738⟩ Tree.empty) ⟨4834, 25, 307422⟩ (Tree.node (Tree.node Tree.empty ⟨4837, 22, 285156⟩ Tree.empty) ⟨4839, 51, 99342⟩ Tree.empty)) ⟨4844, 32, 348⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4864, 29, 71699⟩ Tree.empty) ⟨4872, 32, 349⟩ Tree.empty) ⟨4914, 42, 97969⟩ (Tree.node (Tree.node Tree.empty ⟨4931, 31, 10209⟩ Tree.empty) ⟨4933, 53, 202211⟩ Tree.empty))))

private def part72 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4949, 48, 12289668⟩ Tree.empty) ⟨4958, 52, 8335221⟩ Tree.empty) ⟨4963, 60, 38459671169⟩ (Tree.node (Tree.node Tree.empty ⟨5169, 26, 8987⟩ Tree.empty) ⟨5171, 23, 44944⟩ Tree.empty)) ⟨5174, 44, 87806052249⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5181, 19, 1311056⟩ Tree.empty) ⟨5182, 64, 3514948369⟩ Tree.empty) ⟨5183, 37, 224982⟩ (Tree.node (Tree.node Tree.empty ⟨5184, 21, 72⟩ Tree.empty) ⟨5197, 36, 806⟩ Tree.empty))) ⟨5209, 56, 58922⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5211, 75, 8469⟩ Tree.empty) ⟨5222, 31, 28227969⟩ Tree.empty) ⟨5231, 49, 110335869⟩ (Tree.node (Tree.node Tree.empty ⟨5232, 139, 105845276248⟩ Tree.empty) ⟨5237, 49, 352936⟩ Tree.empty)) ⟨5286, 40, 7369⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5293, 76, 28419561⟩ Tree.empty) ⟨5311, 44, 4074⟩ Tree.empty) ⟨5313, 29, 227783⟩ (Tree.node (Tree.node Tree.empty ⟨5331, 74, 1756234⟩ Tree.empty) ⟨5333, 52, 2448⟩ Tree.empty))))

private def part73 : Tree :=
  (Tree.node part71 ⟨4936, 131, 2919⟩ part72)

private def part74 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5341, 33, 971⟩ Tree.empty) ⟨5344, 40, 15186062⟩ Tree.empty) ⟨5346, 30, 102184⟩ (Tree.node (Tree.node Tree.empty ⟨5357, 35, 180583⟩ Tree.empty) ⟨5362, 53, 45593742933⟩ Tree.empty)) ⟨5364, 31, 1371241⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5366, 27, 819⟩ Tree.empty) ⟨5369, 27, 45796⟩ Tree.empty) ⟨5371, 19, 11114⟩ (Tree.node (Tree.node Tree.empty ⟨5374, 29, 198916⟩ Tree.empty) ⟨5411, 30, 1839⟩ Tree.empty))) ⟨5436, 20, 2129384296081⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5437, 24, 211615209⟩ Tree.empty) ⟨5438, 35, 9218⟩ Tree.empty) ⟨5444, 29, 5764357⟩ (Tree.node (Tree.node Tree.empty ⟨5466, 31, 231039⟩ Tree.empty) ⟨5488, 55, 21361050796⟩ Tree.empty)) ⟨5489, 67, 1558⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5492, 25, 9369721⟩ Tree.empty) ⟨5541, 38, 35946⟩ Tree.empty) ⟨5557, 51, 223068⟩ (Tree.node (Tree.node Tree.empty ⟨5558, 31, 9319⟩ Tree.empty) ⟨5559, 44, 1864⟩ Tree.empty))))

private def part75 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5571, 28, 1866⟩ Tree.empty) ⟨5572, 34, 2835856⟩ Tree.empty) ⟨5581, 40, 12789616⟩ (Tree.node (Tree.node Tree.empty ⟨5586, 91, 18309337344⟩ Tree.empty) ⟨5591, 20, 836⟩ Tree.empty)) ⟨5596, 25, 564⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5613, 44, 1873⟩ Tree.empty) ⟨5618, 32, 29278921⟩ Tree.empty) ⟨5619, 18, 1874⟩ (Tree.node (Tree.node Tree.empty ⟨5624, 46, 2682⟩ Tree.empty) ⟨5794, 30, 16760836⟩ Tree.empty))) ⟨5806, 36, 39916⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5814, 26, 5492⟩ Tree.empty) ⟨5836, 31, 9599656⟩ Tree.empty) ⟨5837, 36, 8977349⟩ (Tree.node (Tree.node Tree.empty ⟨5843, 25, 10859⟩ Tree.empty) ⟨5844, 44, 76187⟩ Tree.empty)) ⟨5861, 93, 1481⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5919, 43, 36463573⟩ Tree.empty) ⟨5921, 24, 43286⟩ Tree.empty) ⟨5922, 30, 31978987⟩ (Tree.node Tree.empty ⟨5933, 32, 844660286⟩ Tree.empty))))

private def part76 : Tree :=
  (Tree.node part74 ⟨5561, 35, 18206402844⟩ part75)

private def part77 : Tree :=
  (Tree.node part73 ⟨5336, 27, 8719⟩ part76)

private def part78 : Tree :=
  (Tree.node part70 ⟨4669, 47, 5338346⟩ part77)

private def part79 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5983, 66, 4324⟩ Tree.empty) ⟨6038, 53, 3339296⟩ Tree.empty) ⟨6056, 40, 17405584⟩ (Tree.node (Tree.node Tree.empty ⟨6064, 45, 62117⟩ Tree.empty) ⟨6087, 38, 1356899481122⟩ Tree.empty)) ⟨6096, 26, 109117⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨6097, 52, 1461599⟩ Tree.empty) ⟨6111, 25, 38481⟩ Tree.empty) ⟨6116, 79, 24546⟩ (Tree.node (Tree.node Tree.empty ⟨6171, 42, 4661⟩ Tree.empty) ⟨6181, 32, 1668541⟩ Tree.empty))) ⟨6186, 89, 974169⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨6196, 31, 232324⟩ Tree.empty) ⟨6211, 43, 348906⟩ Tree.empty) ⟨7041, 27, 2946⟩ (Tree.node (Tree.node Tree.empty ⟨7056, 12, 84⟩ Tree.empty) ⟨7121, 64, 52742⟩ Tree.empty)) ⟨7123, 14, 4718⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨7161, 43, 26744⟩ Tree.empty) ⟨7169, 48, 23666⟩ Tree.empty) ⟨7191, 24, 424⟩ (Tree.node (Tree.node Tree.empty ⟨7196, 26, 21913021436⟩ Tree.empty) ⟨7221, 44, 24936⟩ Tree.empty))))

private def part80 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨7238, 26, 54126761848⟩ Tree.empty) ⟨7241, 29, 287296⟩ Tree.empty) ⟨7249, 62, 4568⟩ (Tree.node (Tree.node Tree.empty ⟨7316, 39, 1867764333⟩ Tree.empty) ⟨7356, 30, 102184⟩ Tree.empty)) ⟨7369, 39, 2838⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨7371, 57, 72215511116841⟩ Tree.empty) ⟨7423, 93, 120409⟩ Tree.empty) ⟨7424, 70, 11743⟩ (Tree.node (Tree.node Tree.empty ⟨7441, 29, 24111⟩ Tree.empty) ⟨7442, 21, 1836156⟩ Tree.empty))) ⟨7448, 117, 53939⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨7456, 33, 53968⟩ Tree.empty) ⟨7458, 59, 2159⟩ Tree.empty) ⟨7462, 20, 10798⟩ (Tree.node (Tree.node Tree.empty ⟨7466, 67, 489174⟩ Tree.empty) ⟨7481, 32, 844660286⟩ Tree.empty)) ⟨7487, 44, 367236⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨7493, 52, 4839⟩ Tree.empty) ⟨7496, 55, 968⟩ Tree.empty) ⟨7656, 44, 1839284⟩ (Tree.node (Tree.node Tree.empty ⟨7663, 38, 54712⟩ Tree.empty) ⟨7671, 21, 8339⟩ Tree.empty))))

private def part81 : Tree :=
  (Tree.node part79 ⟨7236, 139, 105845276248⟩ part80)

private def part82 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨7681, 60, 58041⟩ Tree.empty) ⟨7684, 28, 66878586865171⟩ Tree.empty) ⟨7686, 64, 61544⟩ (Tree.node (Tree.node Tree.empty ⟨7689, 31, 492⟩ Tree.empty) ⟨7696, 8, 4477456⟩ Tree.empty)) ⟨7708, 44, 171476741⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨7709, 50, 7214596⟩ Tree.empty) ⟨7712, 79, 24546⟩ Tree.empty) ⟨7724, 34, 293⟩ (Tree.node (Tree.node Tree.empty ⟨7734, 40, 13657⟩ Tree.empty) ⟨7744, 17, 88⟩ Tree.empty))) ⟨7787, 54, 4933⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨7796, 42, 275924⟩ Tree.empty) ⟨7806, 19, 38416⟩ Tree.empty) ⟨7808, 43, 123491⟩ (Tree.node (Tree.node Tree.empty ⟨7839, 43, 34585231⟩ Tree.empty) ⟨7856, 32, 566⟩ Tree.empty)) ⟨7857, 46, 2216⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨7866, 16, 7921⟩ Tree.empty) ⟨7874, 73, 3498943⟩ Tree.empty) ⟨7921, 15, 89⟩ (Tree.node (Tree.node Tree.empty ⟨7936, 34, 996⟩ Tree.empty) ⟨7959, 44, 24936⟩ Tree.empty))))

private def part83 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨7968, 25, 11158⟩ Tree.empty) ⟨7974, 121, 231385473⟩ Tree.empty) ⟨7987, 36, 279284⟩ (Tree.node (Tree.node Tree.empty ⟨7991, 24, 124181⟩ Tree.empty) ⟨7992, 38, 1356899481122⟩ Tree.empty)) ⟨7999, 28, 1953020291⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8031, 15, 8826841⟩ Tree.empty) ⟨8056, 15, 2126764791⟩ Tree.empty) ⟨8058, 21, 183481⟩ (Tree.node (Tree.node Tree.empty ⟨8064, 23, 449⟩ Tree.empty) ⟨8069, 37, 5837⟩ Tree.empty))) ⟨8281, 21, 91⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨8311, 32, 294⟩ Tree.empty) ⟨8319, 53, 12316⟩ Tree.empty) ⟨8324, 51, 231093741⟩ (Tree.node (Tree.node Tree.empty ⟨8336, 26, 35664784⟩ Tree.empty) ⟨8339, 20, 7134241⟩ Tree.empty)) ⟨8346, 34, 7137236⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8349, 32, 10293⟩ Tree.empty) ⟨8356, 20, 115434⟩ Tree.empty) ⟨8363, 45, 57156⟩ (Tree.node (Tree.node Tree.empty ⟨8367, 37, 11434⟩ Tree.empty) ⟨8418, 32, 367311⟩ Tree.empty))))

private def part84 : Tree :=
  (Tree.node part82 ⟨7961, 28, 1656⟩ part83)

private def part85 : Tree :=
  (Tree.node part81 ⟨7672, 13, 7056⟩ part84)

private def part86 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨8463, 43, 121793296⟩ Tree.empty) ⟨8464, 27, 92⟩ Tree.empty) ⟨8469, 74, 1379563⟩ (Tree.node (Tree.node Tree.empty ⟨8474, 20, 74793⟩ Tree.empty) ⟨8489, 34, 196692⟩ Tree.empty)) ⟨8531, 33, 14159⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8532, 57, 25818⟩ Tree.empty) ⟨8534, 40, 112769027721⟩ Tree.empty) ⟨8537, 45, 115773688⟩ (Tree.node (Tree.node Tree.empty ⟨8542, 20, 201206⟩ Tree.empty) ⟨8548, 112, 11557⟩ Tree.empty))) ⟨8564, 33, 16166556⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨8572, 28, 57866⟩ Tree.empty) ⟨8574, 30, 2357⟩ Tree.empty) ⟨8586, 12, 406⟩ (Tree.node (Tree.node Tree.empty ⟨8594, 22, 11588⟩ Tree.empty) ⟨8596, 46, 47529686⟩ Tree.empty)) ⟨8606, 34, 1559⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8607, 41, 8996024819843⟩ Tree.empty) ⟨8624, 60, 58041⟩ Tree.empty) ⟨8658, 47, 369664⟩ (Tree.node (Tree.node Tree.empty ⟨8664, 50, 1473⟩ Tree.empty) ⟨8671, 28, 9036⟩ Tree.empty))))

private def part87 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨8707, 30, 11664⟩ Tree.empty) ⟨8716, 46, 2334⟩ Tree.empty) ⟨8719, 26, 57121⟩ (Tree.node (Tree.node Tree.empty ⟨8731, 35, 2336⟩ Tree.empty) ⟨8732, 77, 184197⟩ Tree.empty)) ⟨8733, 110, 2851903507086⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8734, 26, 3265249⟩ Tree.empty) ⟨8744, 37, 232338⟩ Tree.empty) ⟨8907, 34, 58986⟩ (Tree.node (Tree.node Tree.empty ⟨8908, 27, 58989⟩ Tree.empty) ⟨8909, 22, 1222⟩ Tree.empty))) ⟨8911, 25, 180244⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨8921, 17, 1056⟩ Tree.empty) ⟨8949, 31, 473⟩ Tree.empty) ⟨8956, 74, 1820549⟩ (Tree.node (Tree.node Tree.empty ⟨8971, 31, 138936⟩ Tree.empty) ⟨8974, 73, 458807832⟩ Tree.empty)) ⟨8986, 124, 26496⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8987, 25, 474⟩ Tree.empty) ⟨8997, 33, 185259321⟩ Tree.empty) ⟨9036, 27, 8336⟩ (Tree.node (Tree.node Tree.empty ⟨9056, 21, 1584⟩ Tree.empty) ⟨9061, 48, 379919⟩ Tree.empty))))

private def part88 : Tree :=
  (Tree.node part86 ⟨8674, 35, 493⟩ part87)

private def part89 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨9064, 51, 1429117⟩ Tree.empty) ⟨9096, 53, 24311⟩ Tree.empty) ⟨9106, 19, 10166⟩ (Tree.node (Tree.node Tree.empty ⟨9183, 36, 5357⟩ Tree.empty) ⟨9192, 27, 26798⟩ Tree.empty)) ⟨9194, 41, 10962⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨9207, 32, 5364⟩ Tree.empty) ⟨9209, 55, 12422⟩ Tree.empty) ⟨9211, 45, 844⟩ (Tree.node (Tree.node Tree.empty ⟨9214, 28, 5366⟩ Tree.empty) ⟨9216, 17, 96⟩ Tree.empty))) ⟨9218, 34, 26836⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨9281, 21, 5591⟩ Tree.empty) ⟨9287, 37, 1505781⟩ Tree.empty) ⟨9289, 44, 130233⟩ (Tree.node (Tree.node Tree.empty ⟨9296, 30, 618467161⟩ Tree.empty) ⟨9298, 95, 14243586⟩ Tree.empty)) ⟨9316, 27, 135424⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨9319, 30, 90071823286⟩ Tree.empty) ⟨9324, 30, 192835484⟩ Tree.empty) ⟨9346, 62, 27171⟩ (Tree.node (Tree.node Tree.empty ⟨9348, 33, 4835299⟩ Tree.empty) ⟨9361, 65, 1116348961⟩ Tree.empty))))

private def part90 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨9366, 31, 9296⟩ Tree.empty) ⟨9369, 50, 73848085467412⟩ Tree.empty) ⟨10157, 22, 23349⟩ (Tree.node (Tree.node Tree.empty ⟨10161, 48, 10869⟩ Tree.empty) ⟨10166, 18, 12321⟩ Tree.empty)) ⟨10186, 57, 75597794⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨10199, 42, 115817491⟩ Tree.empty) ⟨10206, 30, 7241⟩ Tree.empty) ⟨10209, 30, 797⟩ (Tree.node (Tree.node Tree.empty ⟨10214, 21, 408⟩ Tree.empty) ⟨10216, 25, 65028096⟩ Tree.empty))) ⟨10221, 33, 8311⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨10223, 37, 764086⟩ Tree.empty) ⟨10239, 58, 8592207⟩ Tree.empty) ⟨10241, 34, 40221⟩ (Tree.node (Tree.node Tree.empty ⟨10248, 54, 168865238⟩ Tree.empty) ⟨10293, 31, 58948⟩ Tree.empty)) ⟨10306, 43, 114071⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨10323, 40, 4794684⟩ Tree.empty) ⟨10349, 34, 26668⟩ Tree.empty) ⟨10358, 40, 37051569⟩ (Tree.node Tree.empty ⟨10364, 33, 66692⟩ Tree.empty))))

private def part91 : Tree :=
  (Tree.node part89 ⟨9364, 66, 12096⟩ part90)

private def part92 : Tree :=
  (Tree.node part88 ⟨9063, 18, 133046⟩ part91)

private def part93 : Tree :=
  (Tree.node part85 ⟨8443, 29, 352836⟩ part92)

private def part94 : Tree :=
  (Tree.node part78 ⟨5972, 24, 7327849⟩ part93)

private def part95 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨10561, 24, 1456⟩ Tree.empty) ⟨10572, 32, 1668541⟩ Tree.empty) ⟨10588, 39, 19944243421⟩ (Tree.node (Tree.node Tree.empty ⟨10596, 26, 264094⟩ Tree.empty) ⟨10787, 37, 5806⟩ Tree.empty)) ⟨10791, 33, 76696⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨10794, 97, 3458112⟩ Tree.empty) ⟨10796, 43, 217714⟩ Tree.empty) ⟨10798, 19, 61621872⟩ (Tree.node (Tree.node Tree.empty ⟨10812, 48, 47637319⟩ Tree.empty) ⟨10822, 34, 7456⟩ Tree.empty))) ⟨10831, 47, 2866⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨10836, 30, 683406⟩ Tree.empty) ⟨10838, 99, 116510436⟩ Tree.empty) ⟨10839, 30, 1164⟩ (Tree.node (Tree.node Tree.empty ⟨10846, 49, 60186⟩ Tree.empty) ⟨10859, 24, 6989741⟩ Tree.empty)) ⟨10869, 47, 72880369⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨10918, 28, 26718561⟩ Tree.empty) ⟨10949, 23, 1857⟩ Tree.empty) ⟨10962, 40, 692224⟩ (Tree.node (Tree.node Tree.empty ⟨10966, 23, 2221⟩ Tree.empty) ⟨11031, 23, 409⟩ Tree.empty))))

private def part96 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨11096, 31, 2811⟩ Tree.empty) ⟨11113, 28, 1953020291⟩ Tree.empty) ⟨11114, 18, 933⟩ (Tree.node (Tree.node Tree.empty ⟨11119, 45, 115773688⟩ Tree.empty) ⟨11158, 24, 1181⟩ Tree.empty)) ⟨11169, 49, 74098⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨11181, 30, 1430416⟩ Tree.empty) ⟨11186, 36, 15419⟩ Tree.empty) ⟨11208, 48, 147956⟩ (Tree.node (Tree.node Tree.empty ⟨11211, 29, 51719⟩ Tree.empty) ⟨11214, 18, 61873956⟩ Tree.empty))) ⟨11236, 16, 106⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨11249, 28, 619020349⟩ Tree.empty) ⟨11431, 31, 8352846⟩ Tree.empty) ⟨11433, 49, 37072⟩ (Tree.node (Tree.node Tree.empty ⟨11434, 36, 334156⟩ Tree.empty) ⟨11449, 15, 107⟩ Tree.empty)) ⟨11461, 45, 57156⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨11472, 139, 105845276248⟩ Tree.empty) ⟨11482, 39, 3645414221⟩ Tree.empty) ⟨11494, 39, 124949287⟩ (Tree.node (Tree.node Tree.empty ⟨11531, 56, 2341⟩ Tree.empty) ⟨11546, 44, 376704916411⟩ Tree.empty))))

private def part97 : Tree :=
  (Tree.node part95 ⟨11036, 41, 186624⟩ part96)

private def part98 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨11557, 111, 1117926431⟩ Tree.empty) ⟨11581, 62, 13124046⟩ Tree.empty) ⟨11588, 21, 13456⟩ (Tree.node (Tree.node Tree.empty ⟨11592, 29, 37441⟩ Tree.empty) ⟨11621, 29, 5465174⟩ Tree.empty)) ⟨11664, 29, 108⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨11686, 31, 13294⟩ Tree.empty) ⟨11698, 41, 1832198⟩ Tree.empty) ⟨11707, 53, 7493⟩ (Tree.node (Tree.node Tree.empty ⟨11711, 27, 151239⟩ Tree.empty) ⟨11724, 46, 1793⟩ Tree.empty))) ⟨11732, 21, 1211⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨11736, 33, 1692714⟩ Tree.empty) ⟨11739, 24, 211615209⟩ Tree.empty) ⟨11743, 69, 198106⟩ (Tree.node (Tree.node Tree.empty ⟨11781, 35, 4583⟩ Tree.empty) ⟨11789, 74, 1483⟩ Tree.empty)) ⟨11791, 52, 289071⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨11806, 40, 73959⟩ Tree.empty) ⟨11807, 47, 67913⟩ Tree.empty) ⟨11809, 26, 45944⟩ (Tree.node (Tree.node Tree.empty ⟨11819, 32, 75576038⟩ Tree.empty) ⟨11836, 44, 95027673⟩ Tree.empty))))

private def part99 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨11847, 20, 187471⟩ Tree.empty) ⟨11862, 44, 68071⟩ Tree.empty) ⟨11869, 19, 1088⟩ (Tree.node (Tree.node Tree.empty ⟨11871, 42, 2122168489⟩ Tree.empty) ⟨12031, 42, 213659⟩ Tree.empty)) ⟨12056, 99, 549⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨12082, 130, 41926556⟩ Tree.empty) ⟨12086, 35, 4977781⟩ Tree.empty) ⟨12091, 40, 2471⟩ (Tree.node (Tree.node Tree.empty ⟨12096, 65, 7686⟩ Tree.empty) ⟨12156, 76, 28419561⟩ Tree.empty))) ⟨12172, 13, 2849⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨12184, 43, 584322⟩ Tree.empty) ⟨12196, 29, 24111⟩ Tree.empty) ⟨12231, 32, 45509034⟩ (Tree.node (Tree.node Tree.empty ⟨12239, 28, 139452481⟩ Tree.empty) ⟨12246, 40, 30931⟩ Tree.empty)) ⟨12247, 40, 277319⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨12291, 33, 28071⟩ Tree.empty) ⟨12316, 52, 12417⟩ Tree.empty) ⟨12321, 17, 111⟩ (Tree.node (Tree.node Tree.empty ⟨12331, 66, 195491⟩ Tree.empty) ⟨12356, 44, 12184⟩ Tree.empty))))

private def part100 : Tree :=
  (Tree.node part98 ⟨11846, 41, 2721⟩ part99)

private def part101 : Tree :=
  (Tree.node part97 ⟨11548, 36, 24833⟩ part100)

private def part102 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨12406, 57, 61841⟩ Tree.empty) ⟨12408, 26, 13924⟩ Tree.empty) ⟨12412, 58, 437966224988⟩ (Tree.node (Tree.node Tree.empty ⟨12417, 51, 133642156041⟩ Tree.empty) ⟨12422, 54, 168865238⟩ Tree.empty)) ⟨12424, 44, 881066⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨12432, 28, 26718561⟩ Tree.empty) ⟨12433, 101, 155831⟩ Tree.empty) ⟨12472, 41, 5350145186⟩ (Tree.node (Tree.node Tree.empty ⟨12487, 20, 266423227914725931⟩ Tree.empty) ⟨13284, 28, 6850931⟩ Tree.empty))) ⟨13289, 34, 2358⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨13294, 30, 2487⟩ Tree.empty) ⟨13299, 22, 1463361⟩ Tree.empty) ⟨13324, 39, 170802496⟩ (Tree.node (Tree.node Tree.empty ⟨13456, 20, 116⟩ Tree.empty) ⟨13464, 132, 145974724⟩ Tree.empty)) ⟨13494, 26, 412⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨13541, 25, 571⟩ Tree.empty) ⟨13546, 47, 576161⟩ Tree.empty) ⟨13566, 38, 72796⟩ (Tree.node (Tree.node Tree.empty ⟨13611, 31, 54731⟩ Tree.empty) ⟨13624, 18, 696557⟩ Tree.empty))))

private def part103 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨13672, 36, 14616⟩ Tree.empty) ⟨13686, 35, 4794⟩ Tree.empty) ⟨13689, 14, 117⟩ (Tree.node (Tree.node Tree.empty ⟨13699, 47, 7857⟩ Tree.empty) ⟨13711, 37, 1505781⟩ Tree.empty)) ⟨13924, 25, 118⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨13931, 27, 14291⟩ Tree.empty) ⟨13993, 47, 369664⟩ Tree.empty) ⟨13998, 43, 73946⟩ (Tree.node (Tree.node Tree.empty ⟨14039, 61, 26401233⟩ Tree.empty) ⟨14043, 18, 696557⟩ Tree.empty))) ⟨14046, 18, 1089⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨14071, 44, 367236⟩ Tree.empty) ⟨14094, 50, 57063⟩ Tree.empty) ⟨14159, 32, 14874⟩ (Tree.node (Tree.node Tree.empty ⟨14161, 17, 119⟩ Tree.empty) ⟨14186, 41, 2669⟩ Tree.empty)) ⟨14193, 65, 1116348961⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨14194, 39, 17474090348⟩ Tree.empty) ⟨14218, 36, 2981⟩ Tree.empty) ⟨14233, 38, 74564⟩ (Tree.node (Tree.node Tree.empty ⟨14241, 60, 14917⟩ Tree.empty) ⟨14242, 28, 4654858⟩ Tree.empty))))

private def part104 : Tree :=
  (Tree.node part102 ⟨13657, 39, 14608⟩ part103)

private def part105 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨14248, 62, 14039⟩ Tree.empty) ⟨14249, 43, 14682⟩ Tree.empty) ⟨14291, 26, 4999696⟩ (Tree.node (Tree.node Tree.empty ⟨14292, 23, 998711⟩ Tree.empty) ⟨14293, 34, 74721⟩ Tree.empty)) ⟨14296, 47, 123632161⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨14306, 18, 2291⟩ Tree.empty) ⟨14312, 34, 1451207⟩ Tree.empty) ⟨14318, 24, 14292⟩ (Tree.node (Tree.node Tree.empty ⟨14337, 54, 74836⟩ Tree.empty) ⟨14338, 53, 7792366⟩ Tree.empty))) ⟨14349, 41, 357317⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨14366, 25, 23242491⟩ Tree.empty) ⟨14533, 27, 218711⟩ Tree.empty) ⟨14547, 22, 229271046⟩ (Tree.node (Tree.node Tree.empty ⟨14572, 41, 3364603057⟩ Tree.empty) ⟨14608, 38, 171449944⟩ Tree.empty)) ⟨14616, 35, 3808955502493696⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨14621, 27, 58989⟩ Tree.empty) ⟨14669, 37, 1627941737⟩ Tree.empty) ⟨14682, 42, 44494839844⟩ (Tree.node (Tree.node Tree.empty ⟨14684, 27, 572⟩ Tree.empty) ⟨14699, 31, 3031⟩ Tree.empty))))

private def part106 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨14711, 38, 652469⟩ Tree.empty) ⟨14716, 26, 3265249⟩ Tree.empty) ⟨14721, 52, 740542889711⟩ (Tree.node (Tree.node Tree.empty ⟨14732, 25, 15172⟩ Tree.empty) ⟨14744, 43, 217912⟩ Tree.empty)) ⟨14806, 46, 1826209⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨14844, 38, 4687⟩ Tree.empty) ⟨14869, 40, 139739966⟩ Tree.empty) ⟨14872, 48, 47637319⟩ (Tree.node (Tree.node Tree.empty ⟨14874, 31, 5955054561⟩ Tree.empty) ⟨14914, 48, 504608⟩ Tree.empty))) ⟨14917, 59, 3490321⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨14918, 46, 3016373359⟩ Tree.empty) ⟨14919, 30, 31978987⟩ Tree.empty) ⟨14921, 39, 3496536⟩ (Tree.node (Tree.node Tree.empty ⟨14944, 39, 45837⟩ Tree.empty) ⟨14956, 22, 9554281⟩ Tree.empty)) ⟨14958, 54, 47774749⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨14962, 93, 3058⟩ Tree.empty) ⟨14991, 22, 1010546⟩ Tree.empty) ⟨15156, 26, 1159⟩ (Tree.node Tree.empty ⟨15169, 23, 5671707⟩ Tree.empty))))

private def part107 : Tree :=
  (Tree.node part105 ⟨14709, 26, 224069⟩ part106)

private def part108 : Tree :=
  (Tree.node part104 ⟨14246, 66, 889249⟩ part107)

private def part109 : Tree :=
  (Tree.node part101 ⟨12369, 55, 7787⟩ part108)

private def part110 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨15188, 36, 3081⟩ Tree.empty) ⟨15191, 23, 8874966⟩ Tree.empty) ⟨15216, 42, 11846⟩ (Tree.node (Tree.node Tree.empty ⟨15217, 37, 62449⟩ Tree.empty) ⟨15281, 42, 7757341⟩ Tree.empty)) ⟨15289, 111, 8733⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨15311, 54, 1794⟩ Tree.empty) ⟨15312, 72, 6042108361⟩ Tree.empty) ⟨15313, 45, 386706⟩ (Tree.node (Tree.node Tree.empty ⟨15323, 35, 1934159⟩ Tree.empty) ⟨15339, 36, 151185117319⟩ Tree.empty))) ⟨15346, 19, 5308686⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨15348, 45, 68459⟩ Tree.empty) ⟨15356, 31, 3098⟩ Tree.empty) ⟨15411, 41, 10358⟩ (Tree.node (Tree.node Tree.empty ⟨15419, 35, 44736⟩ Tree.empty) ⟨15437, 39, 294849⟩ Tree.empty)) ⟨15464, 36, 185592⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨15469, 36, 1214601471⟩ Tree.empty) ⟨15537, 38, 15581⟩ Tree.empty) ⟨15561, 39, 15593⟩ (Tree.node (Tree.node Tree.empty ⟨15563, 31, 71596⟩ Tree.empty) ⟨15581, 37, 39181⟩ Tree.empty))))

private def part111 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨15593, 38, 15609⟩ Tree.empty) ⟨15594, 47, 9755964⟩ Tree.empty) ⟨15607, 34, 15616⟩ (Tree.node (Tree.node Tree.empty ⟨15609, 37, 15617⟩ Tree.empty) ⟨15614, 41, 48811049⟩ Tree.empty)) ⟨15616, 33, 2993621796⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨15617, 36, 15621⟩ Tree.empty) ⟨15621, 35, 9497864⟩ Tree.empty) ⟨19567, 48, 195492⟩ (Tree.node (Tree.node Tree.empty ⟨19611, 50, 5231⟩ Tree.empty) ⟨19682, 31, 183026586⟩ Tree.empty))) ⟨19683, 27, 39214⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨19696, 26, 18974736⟩ Tree.empty) ⟨19719, 40, 15437⟩ Tree.empty) ⟨19792, 49, 196612⟩ (Tree.node (Tree.node Tree.empty ⟨19808, 34, 196692⟩ Tree.empty) ⟨19816, 30, 196732⟩ Tree.empty)) ⟨20292, 53, 45593742933⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨20347, 122, 7974⟩ Tree.empty) ⟨20413, 32, 199673⟩ Tree.empty) ⟨20436, 24, 15169⟩ (Tree.node (Tree.node Tree.empty ⟨20439, 39, 7992⟩ Tree.empty) ⟨20442, 41, 999072⟩ Tree.empty))))

private def part112 : Tree :=
  (Tree.node part110 ⟨15589, 35, 15607⟩ part111)

private def part113 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨20846, 32, 40356⟩ Tree.empty) ⟨20859, 14, 70342⟩ Tree.empty) ⟨20874, 52, 5557⟩ (Tree.node (Tree.node Tree.empty ⟨21099, 46, 1624⟩ Tree.empty) ⟨21192, 20, 28024997⟩ Tree.empty)) ⟨21461, 49, 193406⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨21536, 25, 16711744⟩ Tree.empty) ⟨21596, 46, 36999311⟩ Tree.empty) ⟨21694, 42, 1538⟩ (Tree.node (Tree.node Tree.empty ⟨21781, 33, 74341⟩ Tree.empty) ⟨21831, 42, 58049⟩ Tree.empty))) ⟨22807, 33, 26382187⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨22834, 35, 211182⟩ Tree.empty) ⟨22911, 26, 1085371⟩ Tree.empty) ⟨22919, 44, 8463⟩ (Tree.node (Tree.node Tree.empty ⟨22932, 89, 649231⟩ Tree.empty) ⟨23034, 56, 42421⟩ Tree.empty)) ⟨23086, 42, 2656⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨23291, 36, 42657⟩ Tree.empty) ⟨23296, 26, 63945839⟩ Tree.empty) ⟨23349, 21, 8542⟩ (Tree.node (Tree.node Tree.empty ⟨23372, 127, 42731⟩ Tree.empty) ⟨23483, 46, 1070811⟩ Tree.empty))))

private def part114 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨23666, 47, 83982301209⟩ Tree.empty) ⟨23983, 24, 43286⟩ Tree.empty) ⟨23992, 75, 495999⟩ (Tree.node (Tree.node Tree.empty ⟨24111, 28, 139452481⟩ Tree.empty) ⟨24162, 77, 217236⟩ Tree.empty)) ⟨24186, 34, 8946081⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨24297, 27, 3403788964⟩ Tree.empty) ⟨24311, 52, 43581⟩ Tree.empty) ⟨24331, 25, 136246436⟩ (Tree.node (Tree.node Tree.empty ⟨24336, 23, 156⟩ Tree.empty) ⟨24546, 78, 1661⟩ Tree.empty))) ⟨24716, 34, 74721⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨24747, 45, 61449921⟩ Tree.empty) ⟨24833, 35, 72777961⟩ Tree.empty) ⟨24868, 40, 241398369⟩ (Tree.node (Tree.node Tree.empty ⟨24869, 28, 2819057787⟩ Tree.empty) ⟨24906, 40, 139739966⟩ Tree.empty)) ⟨24918, 42, 98659⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨24931, 36, 209166⟩ Tree.empty) ⟨24936, 43, 386669⟩ Tree.empty) ⟨24961, 19, 1094⟩ (Tree.node Tree.empty ⟨24964, 45, 158⟩ Tree.empty))))

private def part115 : Tree :=
  (Tree.node part113 ⟨23612, 23, 1718⟩ part114)

private def part116 : Tree :=
  (Tree.node part112 ⟨20586, 45, 7656⟩ part115)

private def part117 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨25847, 40, 3510679374⟩ Tree.empty) ⟨25921, 31, 161⟩ Tree.empty) ⟨26056, 62, 233084⟩ (Tree.node (Tree.node Tree.empty ⟨26061, 29, 66414⟩ Tree.empty) ⟨26074, 48, 504608⟩ Tree.empty)) ⟨26217, 32, 424817336⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨26244, 25, 162⟩ Tree.empty) ⟨26408, 116, 425966380921⟩ Tree.empty) ⟨26467, 30, 28420324⟩ (Tree.node (Tree.node Tree.empty ⟨26496, 123, 20347⟩ Tree.empty) ⟨26534, 20, 9106⟩ Tree.empty))) ⟨26569, 23, 163⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨26668, 33, 20413⟩ Tree.empty) ⟨26724, 113, 137121⟩ Tree.empty) ⟨26736, 40, 20439⟩ (Tree.node (Tree.node Tree.empty ⟨26744, 42, 20442⟩ Tree.empty) ⟨26798, 26, 63945839⟩ Tree.empty)) ⟨26836, 33, 4844⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨26848, 88, 228993⟩ Tree.empty) ⟨27081, 43, 123491⟩ Tree.empty) ⟨27086, 39, 15232395969⟩ (Tree.node (Tree.node Tree.empty ⟨27111, 32, 177731⟩ Tree.empty) ⟨27122, 46, 20586⟩ Tree.empty))))

private def part118 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨27159, 32, 824⟩ Tree.empty) ⟨27171, 61, 41411⟩ Tree.empty) ⟨27187, 51, 5760846⟩ (Tree.node (Tree.node Tree.empty ⟨27249, 47, 1121443⟩ Tree.empty) ⟨27337, 24, 41546⟩ Tree.empty)) ⟨27344, 54, 70312⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨27364, 44, 7808⟩ Tree.empty) ⟨27697, 34, 36156⟩ Tree.empty) ⟨27788, 36, 1164836⟩ (Tree.node (Tree.node Tree.empty ⟨27816, 62, 233084⟩ Tree.empty) ⟨27841, 41, 12246⟩ Tree.empty))) ⟨27868, 22, 104336⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨27869, 39, 3645414221⟩ Tree.empty) ⟨27911, 50, 5837056⟩ Tree.empty) ⟨27932, 52, 5839244⟩ (Tree.node (Tree.node Tree.empty ⟨27961, 67, 196031⟩ Tree.empty) ⟨27966, 57, 1168561⟩ Tree.empty)) ⟨28036, 25, 4186⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨28037, 41, 12247⟩ Tree.empty) ⟨28041, 66, 9361⟩ Tree.empty) ⟨28056, 33, 38390416⟩ (Tree.node (Tree.node Tree.empty ⟨28059, 67, 9364⟩ Tree.empty) ⟨28071, 32, 9366⟩ Tree.empty))))

private def part119 : Tree :=
  (Tree.node part117 ⟨27124, 36, 12866731⟩ part118)

private def part120 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨28089, 51, 9369⟩ Tree.empty) ⟨28121, 37, 5858974⟩ Tree.empty) ⟨28921, 22, 10214⟩ (Tree.node (Tree.node Tree.empty ⟨29241, 20, 171⟩ Tree.empty) ⟨29286, 47, 72880369⟩ Tree.empty)) ⟨29296, 133, 13464⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨29337, 47, 11724⟩ Tree.empty) ⟨29339, 20, 1408⟩ Tree.empty) ⟨29341, 38, 1096⟩ (Tree.node (Tree.node Tree.empty ⟨29367, 36, 148541⟩ Tree.empty) ⟨29584, 49, 172⟩ Tree.empty))) ⟨29683, 26, 21536⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨29741, 29, 73546⟩ Tree.empty) ⟨29863, 16, 43681⟩ Tree.empty) ⟨29908, 27, 44712341⟩ (Tree.node (Tree.node Tree.empty ⟨30442, 33, 13630987⟩ Tree.empty) ⟨30492, 36, 200944⟩ Tree.empty)) ⟨30571, 45, 8933611⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨30599, 31, 8707⟩ Tree.empty) ⟨30856, 111, 1461441⟩ Tree.empty) ⟨30931, 39, 1541⟩ (Tree.node (Tree.node Tree.empty ⟨35319, 51, 3354196413⟩ Tree.empty) ⟨35344, 30, 188⟩ Tree.empty))))

private def part121 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨35619, 39, 1867764333⟩ Tree.empty) ⟨35842, 24, 14790624⟩ Tree.empty) ⟨35848, 32, 73959312⟩ (Tree.node (Tree.node Tree.empty ⟨35931, 46, 264911⟩ Tree.empty) ⟨35946, 37, 103502558931⟩ Tree.empty)) ⟨35948, 36, 948⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨36084, 71, 165921594⟩ Tree.empty) ⟨36123, 41, 1328089⟩ Tree.empty) ⟨36156, 33, 114341⟩ (Tree.node (Tree.node Tree.empty ⟨36411, 33, 39586⟩ Tree.empty) ⟨36456, 28, 57866⟩ Tree.empty))) ⟨36481, 40, 191⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨36499, 64, 292356⟩ Tree.empty) ⟨36847, 61, 964324⟩ Tree.empty) ⟨36864, 32, 192⟩ (Tree.node (Tree.node Tree.empty ⟨36866, 32, 4669921⟩ Tree.empty) ⟨37033, 38, 4811⟩ Tree.empty)) ⟨37072, 48, 4791721⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨37099, 58, 8592207⟩ Tree.empty) ⟨37184, 52, 8324⟩ Tree.empty) ⟨37249, 24, 193⟩ (Tree.node Tree.empty ⟨37297, 44, 10796⟩ Tree.empty))))

private def part122 : Tree :=
  (Tree.node part120 ⟨35556, 24, 211615209⟩ part121)

private def part123 : Tree :=
  (Tree.node part119 ⟨28084, 35, 306181⟩ part122)

private def part124 : Tree :=
  (Tree.node part116 ⟨25818, 56, 28069671⟩ part123)

private def part125 : Tree :=
  (Tree.node part109 ⟨15172, 24, 33168106⟩ part124)

private def part126 : Tree :=
  (Tree.node part94 ⟨10413, 34, 17286223⟩ part125)

private def part127 : Tree :=
  (Tree.node part63 ⟨2946, 26, 7723944⟩ part126)

private def part128 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨37372, 33, 13630987⟩ Tree.empty) ⟨37437, 75, 3140593681⟩ Tree.empty) ⟨37441, 28, 54084⟩ (Tree.node (Tree.node Tree.empty ⟨37459, 18, 3024121⟩ Tree.empty) ⟨38311, 45, 170964871⟩ Tree.empty)) ⟨38336, 33, 309094⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨38342, 31, 54731⟩ Tree.empty) ⟨38416, 18, 196⟩ Tree.empty) ⟨38441, 34, 38336⟩ (Tree.node (Tree.node Tree.empty ⟨38463, 68, 3342458596⟩ Tree.empty) ⟨38481, 24, 10966⟩ Tree.empty))) ⟨38531, 29, 8934121⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨38559, 69, 4449197⟩ Tree.empty) ⟨39031, 67, 2659⟩ Tree.empty) ⟨39108, 28, 2211⟩ (Tree.node (Tree.node Tree.empty ⟨39181, 36, 28084⟩ Tree.empty) ⟨39183, 25, 207936⟩ Tree.empty)) ⟨39188, 49, 4949⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨39214, 26, 4999696⟩ Tree.empty) ⟨39536, 31, 288369⟩ Tree.empty) ⟨39586, 32, 906⟩ (Tree.node (Tree.node Tree.empty ⟨39589, 33, 7692092⟩ Tree.empty) ⟨39706, 52, 740542889711⟩ Tree.empty))))

private def part129 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨39738, 43, 24918⟩ Tree.empty) ⟨39792, 31, 1477056⟩ Tree.empty) ⟨39908, 47, 5338346⟩ (Tree.node (Tree.node Tree.empty ⟨39916, 35, 295321⟩ Tree.empty) ⟨39991, 27, 929296⟩ Tree.empty)) ⟨40186, 62, 1544⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨40198, 49, 11208⟩ Tree.empty) ⟨40221, 33, 935811⟩ Tree.empty) ⟨40231, 23, 5271616⟩ (Tree.node (Tree.node Tree.empty ⟨40297, 48, 75968656⟩ Tree.empty) ⟨40356, 31, 2246⟩ Tree.empty))) ⟨40371, 27, 1934239⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨40456, 22, 232991⟩ Tree.empty) ⟨41411, 60, 7573369⟩ Tree.empty) ⟨41546, 23, 656089⟩ (Tree.node (Tree.node Tree.empty ⟨41623, 39, 1472861⟩ Tree.empty) ⟨41684, 29, 8572⟩ Tree.empty)) ⟨41686, 87, 667044⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨41781, 35, 239060487019561⟩ Tree.empty) ⟨41791, 27, 19696⟩ Tree.empty) ⟨41868, 52, 285961⟩ (Tree.node (Tree.node Tree.empty ⟨42071, 20, 2129384296081⟩ Tree.empty) ⟨42089, 37, 2782992717⟩ Tree.empty))))

private def part130 : Tree :=
  (Tree.node part128 ⟨39711, 28, 389969⟩ part129)

private def part131 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨42166, 43, 73946⟩ Tree.empty) ⟨42218, 41, 44259286⟩ Tree.empty) ⟨42407, 29, 569656124⟩ (Tree.node (Tree.node Tree.empty ⟨42421, 55, 25185286⟩ Tree.empty) ⟨42436, 21, 206⟩ Tree.empty)) ⟨42657, 35, 7724⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨42674, 37, 11548⟩ Tree.empty) ⟨42711, 41, 5344⟩ Tree.empty) ⟨42731, 126, 129197⟩ (Tree.node (Tree.node Tree.empty ⟨42786, 29, 4244⟩ Tree.empty) ⟨42849, 32, 207⟩ Tree.empty))) ⟨42982, 34, 57948⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨42986, 21, 183481⟩ Tree.empty) ⟨42998, 22, 5184⟩ Tree.empty) ⟨43086, 39, 15232395969⟩ (Tree.node (Tree.node Tree.empty ⟨43106, 33, 23547561086⟩ Tree.empty) ⟨43286, 23, 13299⟩ Tree.empty)) ⟨43339, 39, 813796116⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨43417, 81, 881194⟩ Tree.empty) ⟨43543, 50, 2333⟩ Tree.empty) ⟨43568, 43, 36463573⟩ (Tree.node (Tree.node Tree.empty ⟨43569, 38, 54712⟩ Tree.empty) ⟨43581, 51, 9195491⟩ Tree.empty))))

private def part132 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨43744, 23, 921074⟩ Tree.empty) ⟨44666, 128, 1476809⟩ Tree.empty) ⟨44681, 31, 1477056⟩ (Tree.node (Tree.node Tree.empty ⟨44724, 43, 13623543⟩ Tree.empty) ⟨44736, 34, 3304833⟩ Tree.empty)) ⟨44743, 39, 295616⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨44784, 52, 72847⟩ Tree.empty) ⟨44797, 57, 72215511116841⟩ Tree.empty) ⟨44819, 59, 1479336⟩ (Tree.node (Tree.node Tree.empty ⟨44832, 31, 26467⟩ Tree.empty) ⟨44838, 34, 59186⟩ Tree.empty))) ⟨44842, 30, 3308746⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨44869, 19, 61663⟩ Tree.empty) ⟨44944, 22, 212⟩ Tree.empty) ⟨44973, 31, 2371⟩ (Tree.node (Tree.node Tree.empty ⟨44987, 32, 296421⟩ Tree.empty) ⟨45221, 54, 83067461⟩ Tree.empty)) ⟨45369, 18, 213⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨45371, 35, 186863⟩ Tree.empty) ⟨45434, 33, 1856609686274221⟩ Tree.empty) ⟨45448, 32, 26429783⟩ (Tree.node (Tree.node Tree.empty ⟨45796, 26, 214⟩ Tree.empty) ⟨45837, 38, 100516619993⟩ Tree.empty))))

private def part133 : Tree :=
  (Tree.node part131 ⟨43681, 15, 209⟩ part132)

private def part134 : Tree :=
  (Tree.node part130 ⟨42114, 140, 11472⟩ part133)

private def part135 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨45906, 43, 3909⟩ Tree.empty) ⟨45937, 27, 133956⟩ Tree.empty) ⟨45944, 25, 27337⟩ (Tree.node (Tree.node Tree.empty ⟨45981, 88, 41686⟩ Tree.empty) ⟨46067, 40, 121624⟩ Tree.empty)) ⟨46116, 55, 21361050796⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨46181, 26, 2084⟩ Tree.empty) ⟨46449, 33, 2993621796⟩ Tree.empty) ⟨46469, 34, 17286223⟩ (Tree.node (Tree.node Tree.empty ⟨46656, 17, 216⟩ Tree.empty) ⟨46733, 39, 7552959⟩ Tree.empty))) ⟨46737, 46, 384723432⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨46741, 28, 66878586865171⟩ Tree.empty) ⟨46788, 54, 161946731⟩ Tree.empty) ⟨46866, 35, 199921⟩ (Tree.node (Tree.node Tree.empty ⟨50911, 16, 48402087⟩ Tree.empty) ⟨50968, 42, 66448⟩ Tree.empty)) ⟨50996, 68, 5489⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨51062, 69, 1274994⟩ Tree.empty) ⟨51214, 30, 192721⟩ Tree.empty) ⟨51681, 19, 37459⟩ (Tree.node (Tree.node Tree.empty ⟨51709, 28, 573047⟩ Tree.empty) ⟨51719, 28, 45937⟩ Tree.empty))))

private def part136 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨51841, 27, 6096⟩ Tree.empty) ⟨52214, 27, 12408⟩ Tree.empty) ⟨52481, 56, 1789934⟩ (Tree.node (Tree.node Tree.empty ⟨52491, 134, 29296⟩ Tree.empty) ⟨52681, 46, 2680541⟩ Tree.empty)) ⟨52742, 63, 186113⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨53939, 116, 425966380921⟩ Tree.empty) ⟨53968, 32, 504535054313⟩ Tree.empty) ⟨54084, 27, 5814⟩ (Tree.node (Tree.node Tree.empty ⟨54111, 17, 885481⟩ Tree.empty) ⟨54157, 39, 3636197⟩ Tree.empty))) ⟨54289, 54, 233⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨54317, 60, 44819⟩ Tree.empty) ⟨54349, 60, 7458⟩ Tree.empty) ⟨54589, 39, 33718744⟩ (Tree.node (Tree.node Tree.empty ⟨54712, 37, 14218⟩ Tree.empty) ⟨54714, 31, 1039908⟩ Tree.empty)) ⟨54731, 30, 37306⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨54781, 32, 66549⟩ Tree.empty) ⟨54962, 94, 5861⟩ Tree.empty) ⟨54989, 49, 19567⟩ (Tree.node (Tree.node Tree.empty ⟨54994, 35, 2662⟩ Tree.empty) ⟨55481, 44, 607816⟩ Tree.empty))))

private def part137 : Tree :=
  (Tree.node part135 ⟨51721, 55, 15311⟩ part136)

private def part138 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨55589, 28, 8908⟩ Tree.empty) ⟨55856, 30, 41684⟩ Tree.empty) ⟨55989, 29, 382359⟩ (Tree.node (Tree.node Tree.empty ⟨56041, 73, 3071⟩ Tree.empty) ⟨56093, 25, 5921⟩ Tree.empty)) ⟨56112, 31, 5922⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨56169, 14, 237⟩ Tree.empty) ⟨57063, 49, 746496⟩ Tree.empty) ⟨57121, 25, 239⟩ (Tree.node (Tree.node Tree.empty ⟨57156, 44, 254534⟩ Tree.empty) ⟨57438, 35, 32807096⟩ Tree.empty))) ⟨57656, 42, 1784⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨57691, 91, 18309337344⟩ Tree.empty) ⟨57814, 66, 26853124⟩ Tree.empty) ⟨57866, 27, 1671⟩ (Tree.node (Tree.node Tree.empty ⟨57948, 33, 16587109⟩ Tree.empty) ⟨57961, 38, 8495406⟩ Tree.empty)) ⟨58041, 59, 3490321⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨58049, 41, 24868⟩ Tree.empty) ⟨58061, 56, 2694⟩ Tree.empty) ⟨58108, 55, 355823⟩ (Tree.node (Tree.node Tree.empty ⟨58342, 25, 113569⟩ Tree.empty) ⟨58486, 36, 8731⟩ Tree.empty))))

private def part139 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨58718, 48, 13546⟩ Tree.empty) ⟨58919, 25, 4879681⟩ Tree.empty) ⟨58922, 55, 10248⟩ (Tree.node (Tree.node Tree.empty ⟨58948, 30, 151931233711⟩ Tree.empty) ⟨58986, 33, 10710676481⟩ Tree.empty)) ⟨58989, 26, 18974736⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨59049, 24, 243⟩ Tree.empty) ⟨59186, 33, 292997⟩ Tree.empty) ⟨59287, 62, 8507169⟩ (Tree.node (Tree.node Tree.empty ⟨59298, 30, 1701591⟩ Tree.empty) ⟨60186, 48, 342857⟩ Tree.empty))) ⟨60368, 24, 2747⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨60561, 33, 2598544⟩ Tree.empty) ⟨60936, 60, 38459671169⟩ Tree.empty) ⟨60949, 47, 83982301209⟩ (Tree.node (Tree.node Tree.empty ⟨61088, 67, 14246⟩ Tree.empty) ⟨61114, 50, 4058⟩ Tree.empty)) ⟨61474, 76, 918⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨61544, 63, 14248⟩ Tree.empty) ⟨61546, 40, 3911⟩ Tree.empty) ⟨61663, 18, 15521859⟩ (Tree.node Tree.empty ⟨61708, 41, 222636241⟩ Tree.empty))))

private def part140 : Tree :=
  (Tree.node part138 ⟨58668, 36, 41781⟩ part139)

private def part141 : Tree :=
  (Tree.node part137 ⟨55546, 42, 384036⟩ part140)

private def part142 : Tree :=
  (Tree.node part134 ⟨45846, 25, 136246436⟩ part141)

private def part143 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨62037, 25, 2458624⟩ Tree.empty) ⟨62049, 49, 199074⟩ Tree.empty) ⟨62099, 29, 10918⟩ (Tree.node (Tree.node Tree.empty ⟨62117, 44, 3901836⟩ Tree.empty) ⟨62233, 53, 155916⟩ Tree.empty)) ⟨62336, 33, 9128388344⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨62362, 30, 2792⟩ Tree.empty) ⟨62449, 36, 227857⟩ Tree.empty) ⟨66414, 28, 5196108⟩ (Tree.node (Tree.node Tree.empty ⟨66431, 32, 139099⟩ Tree.empty) ⟨66448, 41, 1124613⟩ Tree.empty))) ⟨66549, 31, 697847931⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨66692, 32, 373321⟩ Tree.empty) ⟨67046, 32, 2089⟩ Tree.empty) ⟨67072, 53, 1520599⟩ (Tree.node (Tree.node Tree.empty ⟨67291, 44, 68071⟩ Tree.empty) ⟨67697, 58, 9090546⟩ Tree.empty)) ⟨67913, 46, 287336⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨67934, 126, 129197⟩ Tree.empty) ⟨68071, 43, 2917⟩ Tree.empty) ⟨68319, 42, 27841⟩ (Tree.node (Tree.node Tree.empty ⟨68346, 41, 5350145186⟩ Tree.empty) ⟨68369, 29, 1787⟩ Tree.empty))))

private def part144 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨68532, 39, 26863489⟩ Tree.empty) ⟨69719, 56, 5434187⟩ Tree.empty) ⟨69781, 26, 10216⟩ (Tree.node (Tree.node Tree.empty ⟨69846, 26, 2882356⟩ Tree.empty) ⟨69909, 40, 13324⟩ Tree.empty)) ⟨69964, 44, 73932⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨69998, 51, 231093741⟩ Tree.empty) ⟨70239, 27, 76817⟩ Tree.empty) ⟨70312, 53, 41868⟩ (Tree.node (Tree.node Tree.empty ⟨70339, 48, 39908⟩ Tree.empty) ⟨70342, 13, 223444⟩ Tree.empty))) ⟨70469, 52, 27187⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨70471, 49, 9061⟩ Tree.empty) ⟨70846, 63, 40186⟩ Tree.empty) ⟨71437, 34, 99359⟩ (Tree.node (Tree.node Tree.empty ⟨71546, 31, 2832489⟩ Tree.empty) ⟨71596, 30, 914936⟩ Tree.empty)) ⟨71699, 28, 1461107⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨71706, 61, 14241⟩ Tree.empty) ⟨71808, 34, 2996⟩ Tree.empty) ⟨72796, 37, 15464⟩ (Tree.node (Tree.node Tree.empty ⟨72847, 51, 124746561⟩ Tree.empty) ⟨72921, 28, 37613661⟩ Tree.empty))))

private def part145 : Tree :=
  (Tree.node part143 ⟨68459, 44, 10306⟩ part144)

private def part146 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨73406, 23, 8909⟩ Tree.empty) ⟨73446, 77, 217236⟩ Tree.empty) ⟨73457, 43, 584322⟩ (Tree.node (Tree.node Tree.empty ⟨73546, 28, 8415536⟩ Tree.empty) ⟨73624, 74, 2182⟩ Tree.empty)) ⟨73932, 43, 237498921⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨73946, 42, 327635411⟩ Tree.empty) ⟨73959, 39, 3380797⟩ Tree.empty) ⟨74098, 48, 222546724⟩ (Tree.node (Tree.node Tree.empty ⟨74123, 36, 4511871⟩ Tree.empty) ⟨74297, 44, 76187⟩ Tree.empty))) ⟨74341, 32, 11096⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨74564, 37, 30492⟩ Tree.empty) ⟨74713, 39, 3056⟩ Tree.empty) ⟨74721, 33, 2436⟩ (Tree.node (Tree.node Tree.empty ⟨74793, 19, 14306⟩ Tree.empty) ⟨74831, 44, 171476741⟩ Tree.empty)) ⟨74836, 53, 1069594⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨74946, 30, 26507361⟩ Tree.empty) ⟨75814, 42, 1117⟩ Tree.empty) ⟨75821, 17, 11236⟩ (Tree.node (Tree.node Tree.empty ⟨75949, 78, 8732⟩ Tree.empty) ⟨76046, 80, 1779286⟩ Tree.empty))))

private def part147 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨76187, 43, 3086⟩ Tree.empty) ⟨76496, 58, 7807408⟩ Tree.empty) ⟨76533, 31, 3093⟩ (Tree.node (Tree.node Tree.empty ⟨76696, 32, 1443086⟩ Tree.empty) ⟨76721, 51, 124746561⟩ Tree.empty)) ⟨76816, 40, 35619⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨76817, 26, 7723944⟩ Tree.empty) ⟨76868, 52, 6054215582⟩ Tree.empty) ⟨77169, 29, 139801606⟩ (Tree.node (Tree.node Tree.empty ⟨77194, 37, 3913⟩ Tree.empty) ⟨77294, 27, 741612⟩ Tree.empty))) ⟨77411, 37, 148494⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨77466, 35, 98596⟩ Tree.empty) ⟨77731, 70, 38559⟩ Tree.empty) ⟨77786, 70, 14558619⟩ (Tree.node (Tree.node Tree.empty ⟨77939, 64, 52742⟩ Tree.empty) ⟨77973, 29, 312481⟩ Tree.empty)) ⟨78049, 41, 1118⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨78064, 27, 4651686⟩ Tree.empty) ⟨97968, 43, 978121⟩ Tree.empty) ⟨97969, 41, 313⟩ (Tree.node (Tree.node Tree.empty ⟨98596, 34, 314⟩ Tree.empty) ⟨98659, 41, 25847⟩ Tree.empty))))

private def part148 : Tree :=
  (Tree.node part146 ⟨76086, 36, 334156⟩ part147)

private def part149 : Tree :=
  (Tree.node part145 ⟨72962, 29, 776106⟩ part148)

private def part150 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨99359, 33, 5265214⟩ Tree.empty) ⟨99856, 26, 316⟩ Tree.empty) ⟨99868, 98, 994618104569⟩ (Tree.node (Tree.node Tree.empty ⟨99962, 35, 239060487019561⟩ Tree.empty) ⟨100807, 22, 8457749⟩ Tree.empty)) ⟨101124, 23, 318⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨102184, 29, 199789⟩ Tree.empty) ⟨102319, 35, 199921⟩ Tree.empty) ⟨103041, 19, 321⟩ (Tree.node (Tree.node Tree.empty ⟨103084, 17, 896218⟩ Tree.empty) ⟨104156, 64, 3966⟩ Tree.empty))) ⟨104174, 38, 8069⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨104336, 21, 230781⟩ Tree.empty) ⟨104748, 23, 40456⟩ Tree.empty) ⟨107031, 52, 4666656⟩ (Tree.node (Tree.node Tree.empty ⟨107099, 71, 4334951571⟩ Tree.empty) ⟨107791, 39, 1755196⟩ Tree.empty)) ⟨108971, 22, 1436⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨109117, 25, 1910561⟩ Tree.empty) ⟨109196, 73, 204486054991⟩ Tree.empty) ⟨113299, 53, 5259363⟩ (Tree.node (Tree.node Tree.empty ⟨113569, 24, 337⟩ Tree.empty) ⟨114071, 42, 42218⟩ Tree.empty))))

private def part151 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨114341, 32, 1756096⟩ Tree.empty) ⟨114831, 20, 7134241⟩ Tree.empty) ⟨114921, 23, 339⟩ (Tree.node (Tree.node Tree.empty ⟨115434, 19, 5308686⟩ Tree.empty) ⟨116472, 58, 8532⟩ Tree.empty)) ⟨116711, 55, 343649198656⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨116839, 117, 26408⟩ Tree.empty) ⟨117037, 78, 4677732⟩ Tree.empty) ⟨117161, 30, 42786⟩ (Tree.node (Tree.node Tree.empty ⟨117356, 37, 2816⟩ Tree.empty) ⟨117961, 36, 1073296⟩ Tree.empty))) ⟨118336, 15, 344⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨118572, 36, 9520844⟩ Tree.empty) ⟨118662, 23, 215296⟩ Tree.empty) ⟨119716, 25, 346⟩ (Tree.node (Tree.node Tree.empty ⟨120409, 92, 347⟩ Tree.empty) ⟨121611, 65, 41326929356⟩ Tree.empty)) ⟨121624, 39, 5449162⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨121716, 20, 2129384296081⟩ Tree.empty) ⟨122924, 31, 8803089⟩ Tree.empty) ⟨123061, 48, 10831⟩ (Tree.node (Tree.node Tree.empty ⟨123296, 42, 327635411⟩ Tree.empty) ⟨123346, 50, 4866436⟩ Tree.empty))))

private def part152 : Tree :=
  (Tree.node part150 ⟨114244, 30, 338⟩ part151)

private def part153 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨123491, 42, 119886046⟩ Tree.empty) ⟨124121, 29, 387420489⟩ Tree.empty) ⟨124181, 23, 2446096⟩ (Tree.node (Tree.node Tree.empty ⟨124846, 52, 9064⟩ Tree.empty) ⟨129197, 125, 8986⟩ Tree.empty)) ⟨130156, 28, 2819057787⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨130163, 72, 36084⟩ Tree.empty) ⟨130233, 43, 1576070944⟩ Tree.empty) ⟨130292, 82, 3412849664⟩ (Tree.node (Tree.node Tree.empty ⟨130321, 15, 361⟩ Tree.empty) ⟨130973, 32, 3389281⟩ Tree.empty))) ⟨131044, 27, 362⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨132312, 107, 5463356⟩ Tree.empty) ⟨132364, 52, 973711⟩ Tree.empty) ⟨132496, 35, 364⟩ (Tree.node (Tree.node Tree.empty ⟨132721, 63, 566436⟩ Tree.empty) ⟨132861, 88, 1139066⟩ Tree.empty)) ⟨132912, 36, 227857⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨133046, 17, 50911⟩ Tree.empty) ⟨133658, 106, 997913089936⟩ Tree.empty) ⟨133956, 26, 366⟩ (Tree.node (Tree.node Tree.empty ⟨135312, 89, 45981⟩ Tree.empty) ⟨135424, 26, 368⟩ Tree.empty))))

private def part154 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨137121, 112, 5467673⟩ Tree.empty) ⟨137421, 31, 117161⟩ Tree.empty) ⟨138936, 30, 207644706⟩ (Tree.node (Tree.node Tree.empty ⟨138969, 22, 232991⟩ Tree.empty) ⟨139099, 31, 9324⟩ Tree.empty)) ⟨139121, 29, 1037848374⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨139314, 18, 46656⟩ Tree.empty) ⟨139816, 34, 9348⟩ Tree.empty) ⟨139822, 29, 46741⟩ (Tree.node (Tree.node Tree.empty ⟨139833, 37, 1168571⟩ Tree.empty) ⟨139946, 22, 42986⟩ Tree.empty))) ⟨139992, 137, 1051106⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨140364, 37, 1170787⟩ Tree.empty) ⟨140571, 36, 46866⟩ Tree.empty) ⟨145242, 51, 5760846⟩ (Tree.node (Tree.node Tree.empty ⟨145541, 38, 2821⟩ Tree.empty) ⟨147956, 47, 45495183616⟩ Tree.empty)) ⟨148372, 33, 66431⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨148494, 36, 317162287⟩ Tree.empty) ⟨148541, 35, 1014946⟩ Tree.empty) ⟨148563, 36, 220432469⟩ (Tree.node Tree.empty ⟨148992, 38, 75607950961⟩ Tree.empty))))

private def part155 : Tree :=
  (Tree.node part153 ⟨136161, 20, 369⟩ part154)

private def part156 : Tree :=
  (Tree.node part152 ⟨123356, 65, 1441⟩ part155)

private def part157 : Tree :=
  (Tree.node part149 ⟨99342, 50, 207319⟩ part156)

private def part158 : Tree :=
  (Tree.node part142 ⟨61841, 56, 51721⟩ part157)

private def part159 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨151184, 36, 2822⟩ Tree.empty) ⟨151239, 26, 39183⟩ Tree.empty) ⟨151461, 57, 11531⟩ (Tree.node (Tree.node Tree.empty ⟨151496, 141, 42114⟩ Tree.empty) ⟨151784, 34, 3972⟩ Tree.empty)) ⟨153921, 42, 182089⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨155183, 33, 10710676481⟩ Tree.empty) ⟨155831, 100, 207992424⟩ Tree.empty) ⟨155916, 52, 44368321⟩ (Tree.node (Tree.node Tree.empty ⟨176442, 33, 573984366⟩ Tree.empty) ⟨176443, 32, 27833939⟩ Tree.empty))) ⟨177241, 21, 421⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨177731, 31, 18941684⟩ Tree.empty) ⟨177993, 72, 5484972667⟩ Tree.empty) ⟨179369, 40, 10588⟩ (Tree.node (Tree.node Tree.empty ⟨180196, 26, 4746⟩ Tree.empty) ⟨180244, 24, 33168106⟩ Tree.empty)) ⟨180348, 42, 4748⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨180583, 34, 6639856⟩ Tree.empty) ⟨180874, 35, 211182⟩ Tree.empty) ⟨182043, 50, 40198⟩ (Tree.node (Tree.node Tree.empty ⟨182089, 41, 11618899681⟩ Tree.empty) ⟨182341, 47, 232149038996777841⟩ Tree.empty))))

private def part160 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨183481, 20, 266423227914725931⟩ Tree.empty) ⟨184197, 76, 23992⟩ Tree.empty) ⟨184319, 36, 1462⟩ (Tree.node (Tree.node Tree.empty ⟨185457, 31, 3009239⟩ Tree.empty) ⟨185592, 35, 2064248356⟩ Tree.empty)) ⟨185782, 28, 4819⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨185831, 23, 131590366⟩ Tree.empty) ⟨186113, 62, 3014557⟩ Tree.empty) ⟨186546, 26, 3347661⟩ (Tree.node (Tree.node Tree.empty ⟨186563, 27, 269956⟩ Tree.empty) ⟨186624, 40, 432⟩ Tree.empty))) ⟨186863, 34, 4833⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨187188, 35, 24186⟩ Tree.empty) ⟨187306, 26, 2459⟩ Tree.empty) ⟨187439, 29, 270589⟩ (Tree.node (Tree.node Tree.empty ⟨187471, 19, 139314⟩ Tree.empty) ⟨187489, 23, 433⟩ Tree.empty)) ⟨191844, 29, 438⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨192063, 41, 6847657⟩ Tree.empty) ⟨192288, 47, 6851666⟩ Tree.empty) ⟨192711, 43, 22961594⟩ (Tree.node (Tree.node Tree.empty ⟨192721, 29, 439⟩ Tree.empty) ⟨193406, 48, 182341⟩ Tree.empty))))

private def part161 : Tree :=
  (Tree.node part159 ⟨183292, 28, 66878586865171⟩ part160)

private def part162 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨194972, 65, 254596⟩ Tree.empty) ⟨195416, 20, 617796⟩ Tree.empty) ⟨195489, 48, 75968656⟩ (Tree.node (Tree.node Tree.empty ⟨195491, 65, 17014546⟩ Tree.empty) ⟨195492, 47, 9755964⟩ Tree.empty)) ⟨196031, 66, 1466⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨196249, 17, 443⟩ Tree.empty) ⟨196612, 48, 15492096⟩ Tree.empty) ⟨196692, 33, 387381124⟩ (Tree.node (Tree.node Tree.empty ⟨196732, 29, 387420489⟩ Tree.empty) ⟨198106, 68, 28059⟩ Tree.empty))) ⟨198361, 43, 34585231⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨198916, 28, 446⟩ Tree.empty) ⟨199074, 48, 882322⟩ Tree.empty) ⟨199673, 31, 55856⟩ (Tree.node (Tree.node Tree.empty ⟨199789, 28, 36632671⟩ Tree.empty) ⟨199809, 22, 447⟩ Tree.empty)) ⟨199921, 34, 226536⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨200944, 35, 3808955502493696⟩ Tree.empty) ⟨201206, 19, 11214⟩ Tree.empty) ⟨202061, 50, 2831⟩ (Tree.node (Tree.node Tree.empty ⟨202211, 52, 548924431156⟩ Tree.empty) ⟨202372, 40, 1405806⟩ Tree.empty))))

private def part163 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨207319, 49, 110335869⟩ Tree.empty) ⟨207724, 31, 2832⟩ Tree.empty) ⟨207936, 24, 456⟩ (Tree.node (Tree.node Tree.empty ⟨209166, 35, 3808955502493696⟩ Tree.empty) ⟨209186, 57, 2126685456⟩ Tree.empty)) ⟨210938, 40, 11482⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨211182, 34, 287216⟩ Tree.empty) ⟨211563, 27, 7186874⟩ Tree.empty) ⟨213296, 45, 11546⟩ (Tree.node (Tree.node Tree.empty ⟨213444, 16, 462⟩ Tree.empty) ⟨213659, 41, 1472⟩ Tree.empty))) ⟨213711, 43, 12031⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨213944, 36, 99962⟩ Tree.empty) ⟨214369, 14, 463⟩ Tree.empty) ⟨214742, 20, 5181⟩ (Tree.node (Tree.node Tree.empty ⟨214784, 24, 70926436⟩ Tree.empty) ⟨214999, 30, 11592⟩ Tree.empty)) ⟨215296, 22, 464⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨215586, 22, 8281⟩ Tree.empty) ⟨217031, 60, 1273659⟩ Tree.empty) ⟨217096, 44, 130233⟩ (Tree.node (Tree.node Tree.empty ⟨217156, 28, 466⟩ Tree.empty) ⟨217236, 76, 5211⟩ Tree.empty))))

private def part164 : Tree :=
  (Tree.node part162 ⟨202464, 29, 11249⟩ part163)

private def part165 : Tree :=
  (Tree.node part161 ⟨193424, 27, 2199⟩ part164)

private def part166 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨217714, 42, 291624⟩ Tree.empty) ⟨217912, 42, 2122168489⟩ Tree.empty) ⟨218089, 19, 467⟩ (Tree.node (Tree.node Tree.empty ⟨218533, 57, 292172⟩ Tree.empty) ⟨218711, 26, 2031⟩ Tree.empty)) ⟨222784, 10, 472⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨223068, 50, 295188⟩ Tree.empty) ⟨223091, 38, 1541416⟩ Tree.empty) ⟨223444, 12, 1287337⟩ (Tree.node (Tree.node Tree.empty ⟨223987, 34, 16535466⟩ Tree.empty) ⟨224069, 25, 3307699⟩ Tree.empty))) ⟨224074, 32, 4919982⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨224231, 136, 1432809⟩ Tree.empty) ⟨224982, 36, 151185117319⟩ Tree.empty) ⟨225946, 89, 132861⟩ (Tree.node (Tree.node Tree.empty ⟨226536, 33, 10393306239⟩ Tree.empty) ⟨226714, 30, 2467⟩ Tree.empty)) ⟨226839, 30, 2033⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨226848, 34, 695289⟩ Tree.empty) ⟨227296, 45, 958686⟩ Tree.empty) ⟨227783, 28, 5336⟩ (Tree.node (Tree.node Tree.empty ⟨227857, 35, 3335541⟩ Tree.empty) ⟨228936, 48, 668686⟩ Tree.empty))))

private def part167 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨230781, 20, 5371⟩ Tree.empty) ⟨231039, 30, 5374⟩ Tree.empty) ⟨232324, 30, 482⟩ (Tree.node (Tree.node Tree.empty ⟨232338, 36, 254294⟩ Tree.empty) ⟨232991, 21, 1508411⟩ Tree.empty)) ⟨233084, 61, 43480471⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨233289, 27, 483⟩ Tree.empty) ⟨233932, 29, 84492864⟩ Tree.empty) ⟨234082, 39, 3380797⟩ (Tree.node (Tree.node Tree.empty ⟨254294, 35, 223987⟩ Tree.empty) ⟨254534, 43, 10199⟩ Tree.empty))) ⟨254596, 64, 134119561⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨257122, 47, 26910874⟩ Tree.empty) ⟨257668, 27, 929296⟩ Tree.empty) ⟨257749, 29, 12432⟩ (Tree.node (Tree.node Tree.empty ⟨260181, 20, 103041⟩ Tree.empty) ⟨260844, 47, 4899312⟩ Tree.empty)) ⟨262361, 42, 307231⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨263664, 67, 111239092⟩ Tree.empty) ⟨264094, 25, 5437⟩ Tree.empty) ⟨264208, 29, 13038541⟩ (Tree.node (Tree.node Tree.empty ⟨264911, 45, 12632869⟩ Tree.empty) ⟨265187, 39, 116359369⟩ Tree.empty))))

private def part168 : Tree :=
  (Tree.node part166 ⟨228993, 87, 2629573⟩ part167)

private def part169 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨269689, 26, 109117⟩ Tree.empty) ⟨269834, 24, 195195547⟩ Tree.empty) ⟨269924, 37, 4838944⟩ (Tree.node (Tree.node Tree.empty ⟨269956, 26, 1491⟩ Tree.empty) ⟨270589, 28, 14533⟩ Tree.empty)) ⟨271686, 34, 2044⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨271861, 24, 25273586⟩ Tree.empty) ⟨272939, 33, 1492⟩ Tree.empty) ⟨273413, 46, 1579216606⟩ (Tree.node (Tree.node Tree.empty ⟨274744, 100, 10838⟩ Tree.empty) ⟨274969, 36, 5438⟩ Tree.empty))) ⟨275924, 41, 1493⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨277311, 31, 5341247669⟩ Tree.empty) ⟨277319, 39, 15232395969⟩ Tree.empty) ⟨279284, 35, 18968569⟩ (Tree.node (Tree.node Tree.empty ⟨279534, 62, 36847⟩ Tree.empty) ⟨279866, 46, 2046⟩ Tree.empty)) ⟨280406, 93, 120409⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨285156, 21, 534⟩ Tree.empty) ⟨285961, 51, 2910436⟩ Tree.empty) ⟨286681, 28, 682459⟩ (Tree.node (Tree.node Tree.empty ⟨287216, 33, 2846⟩ Tree.empty) ⟨287296, 28, 536⟩ Tree.empty))))

private def part170 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨288369, 30, 537⟩ Tree.empty) ⟨288546, 45, 217385536⟩ Tree.empty) ⟨289071, 51, 182043⟩ (Tree.node (Tree.node Tree.empty ⟨289797, 45, 67291⟩ Tree.empty) ⟨290348, 31, 51214⟩ Tree.empty)) ⟨291624, 41, 71949939193561⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨292098, 80, 1779286⟩ Tree.empty) ⟨292172, 56, 755413⟩ Tree.empty) ⟨292356, 63, 27816⟩ (Tree.node (Tree.node Tree.empty ⟨292681, 17, 541⟩ Tree.empty) ⟨292909, 50, 2847⟩ Tree.empty))) ⟨292997, 32, 9529569⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨293663, 41, 42336471⟩ Tree.empty) ⟨294533, 26, 1695966⟩ Tree.empty) ⟨294849, 38, 543⟩ (Tree.node (Tree.node Tree.empty ⟨295188, 49, 139405249⟩ Tree.empty) ⟨295321, 34, 7751367236⟩ Tree.empty)) ⟨295346, 26, 2965284⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨295457, 36, 8493119⟩ Tree.empty) ⟨295616, 38, 8495406⟩ Tree.empty) ⟨295936, 18, 544⟩ (Tree.node Tree.empty ⟨296081, 80, 6116⟩ Tree.empty))))

private def part171 : Tree :=
  (Tree.node part169 ⟨287336, 45, 1898170624⟩ part170)

private def part172 : Tree :=
  (Tree.node part168 ⟨265474, 26, 3901666⟩ part171)

private def part173 : Tree :=
  (Tree.node part165 ⟨217421, 53, 901082794⟩ part172)

private def part174 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨296611, 24, 187489⟩ Tree.empty) ⟨296807, 20, 2724⟩ Tree.empty) ⟨302682, 42, 7757341⟩ (Tree.node (Tree.node Tree.empty ⟨304916, 30, 12196⟩ Tree.empty) ⟨305471, 61, 60936⟩ Tree.empty)) ⟨305869, 50, 73848085467412⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨306181, 34, 1756041⟩ Tree.empty) ⟨307192, 35, 614201239⟩ Tree.empty) ⟨307231, 41, 76816⟩ (Tree.node (Tree.node Tree.empty ⟨307422, 24, 7327849⟩ Tree.empty) ⟨308612, 44, 6211⟩ Tree.empty))) ⟨309091, 52, 615346⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨309094, 32, 16527114⟩ Tree.empty) ⟨309114, 136, 4826809⟩ Tree.empty) ⟨309296, 49, 70339⟩ (Tree.node (Tree.node Tree.empty ⟨310249, 26, 557⟩ Tree.empty) ⟨310498, 32, 14117065511059⟩ Tree.empty)) ⟨310869, 38, 9287⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨311239, 60, 5615148717⟩ Tree.empty) ⟨311794, 44, 3901836⟩ Tree.empty) ⟨312481, 28, 559⟩ (Tree.node (Tree.node Tree.empty ⟨334156, 35, 1934159⟩ Tree.empty) ⟨335811, 38, 14669⟩ Tree.empty))))

private def part175 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨338724, 45, 582⟩ Tree.empty) ⟨339749, 42, 14572⟩ Tree.empty) ⟨341596, 48, 668686⟩ (Tree.node (Tree.node Tree.empty ⟨342857, 47, 576161⟩ Tree.empty) ⟨343114, 37, 9183⟩ Tree.empty)) ⟨347734, 31, 371789⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨348906, 42, 44494839844⟩ Tree.empty) ⟨349111, 57, 52481⟩ Tree.empty) ⟨349281, 22, 591⟩ (Tree.node (Tree.node Tree.empty ⟨349339, 39, 37033⟩ Tree.empty) ⟨349949, 31, 2857⟩ Tree.empty))) ⟨351616, 103, 1898546⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨352836, 28, 594⟩ Tree.empty) ⟨352936, 48, 147956⟩ Tree.empty) ⟨354824, 30, 196732⟩ (Tree.node (Tree.node Tree.empty ⟨355216, 10, 596⟩ Tree.empty) ⟨355806, 53, 11791⟩ Tree.empty)) ⟨355811, 44, 4632431⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨355823, 54, 1864091⟩ Tree.empty) ⟨357317, 40, 14944⟩ Tree.empty) ⟨357457, 43, 23086⟩ (Tree.node (Tree.node Tree.empty ⟨357788, 118, 116839⟩ Tree.empty) ⟨357868, 34, 62336⟩ Tree.empty))))

private def part176 : Tree :=
  (Tree.node part174 ⟨337339, 54, 62233⟩ part175)

private def part177 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨364336, 36, 1273281⟩ Tree.empty) ⟨365571, 49, 4236⟩ Tree.empty) ⟨366558, 62, 1117739⟩ (Tree.node (Tree.node Tree.empty ⟨367236, 43, 606⟩ Tree.empty) ⟨367311, 31, 5794⟩ Tree.empty)) ⟨368449, 20, 607⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨369664, 46, 608⟩ Tree.empty) ⟨370413, 72, 5484972667⟩ Tree.empty) ⟨371532, 32, 504535054313⟩ (Tree.node (Tree.node Tree.empty ⟨371789, 30, 2890596⟩ Tree.empty) ⟨371856, 31, 3049⟩ Tree.empty))) ⟨371863, 29, 51709⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨372821, 70, 2861⟩ Tree.empty) ⟨373321, 31, 611⟩ Tree.empty) ⟨374544, 36, 612⟩ (Tree.node (Tree.node Tree.empty ⟨379539, 40, 46733⟩ Tree.empty) ⟨379919, 47, 183574317⟩ Tree.empty)) ⟨380284, 119, 357788⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨382359, 28, 77294⟩ Tree.empty) ⟨382783, 29, 84492864⟩ Tree.empty) ⟨382859, 49, 59009175614949849⟩ (Tree.node (Tree.node Tree.empty ⟨383107, 27, 1934239⟩ Tree.empty) ⟨383708, 35, 9497864⟩ Tree.empty))))

private def part178 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨386669, 42, 2649056⟩ Tree.empty) ⟨386706, 44, 16949866⟩ Tree.empty) ⟨389314, 28, 389969⟩ (Tree.node (Tree.node Tree.empty ⟨389368, 22, 389996⟩ Tree.empty) ⟨389969, 27, 1057938⟩ Tree.empty)) ⟨389996, 21, 2864⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨489164, 49, 195489⟩ Tree.empty) ⟨489174, 66, 195491⟩ Tree.empty) ⟨491549, 48, 13993⟩ (Tree.node (Tree.node Tree.empty ⟨494682, 27, 4914713⟩ Tree.empty) ⟨495491, 39, 1664546⟩ Tree.empty))) ⟨495999, 74, 7874⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨499124, 21, 368449⟩ Tree.empty) ⟨504608, 47, 83982301209⟩ Tree.empty) ⟨507308, 48, 622129716⟩ (Tree.node (Tree.node Tree.empty ⟨507912, 26, 7968⟩ Tree.empty) ⟨508117, 36, 1749199⟩ Tree.empty)) ⟨511872, 29, 7999⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨514811, 45, 386706⟩ Tree.empty) ⟨522856, 22, 1010546⟩ Tree.empty) ⟨527419, 35, 1014946⟩ (Tree.node Tree.empty ⟨535807, 65, 602947661⟩ Tree.empty))))

private def part179 : Tree :=
  (Tree.node part177 ⟨384036, 41, 14869⟩ part178)

private def part180 : Tree :=
  (Tree.node part176 ⟨358686, 44, 22477081⟩ part179)

private def part181 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨566436, 62, 8507169⟩ Tree.empty) ⟨573047, 27, 1057938⟩ Tree.empty) ⟨573344, 31, 680562⟩ (Tree.node (Tree.node Tree.empty ⟨576161, 46, 16366621⟩ Tree.empty) ⟨584322, 42, 213659⟩ Tree.empty)) ⟨586121, 33, 668711438⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨586216, 53, 124846⟩ Tree.empty) ⟨601046, 40, 43339⟩ Tree.empty) ⟨606181, 51, 133642156041⟩ (Tree.node (Tree.node Tree.empty ⟨607816, 43, 217912⟩ Tree.empty) ⟨615346, 51, 19611⟩ Tree.empty))) ⟨617796, 19, 786⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨621096, 123, 41710939⟩ Tree.empty) ⟨624621, 22, 9647739⟩ Tree.empty) ⟨645481, 22, 140351409⟩ (Tree.node (Tree.node Tree.empty ⟨649231, 88, 1139066⟩ Tree.empty) ⟨652469, 37, 148563⟩ Tree.empty)) ⟨652661, 114, 5645194⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨656089, 22, 9056⟩ Tree.empty) ⟨660948, 37, 508117⟩ Tree.empty) ⟨660969, 27, 813⟩ (Tree.node (Tree.node Tree.empty ⟨666737, 38, 63792169⟩ Tree.empty) ⟨667044, 86, 5067487⟩ Tree.empty))))

private def part182 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨668686, 47, 982081⟩ Tree.empty) ⟨676237, 42, 9194⟩ Tree.empty) ⟨680562, 30, 90071823286⟩ (Tree.node (Tree.node Tree.empty ⟨682459, 27, 46181⟩ Tree.empty) ⟨683406, 29, 13284⟩ Tree.empty)) ⟨683714, 16, 3480783⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨692224, 39, 832⟩ Tree.empty) ⟨695289, 33, 20846⟩ Tree.empty) ⟨696557, 17, 4173⟩ (Tree.node (Tree.node Tree.empty ⟨696624, 28, 233289⟩ Tree.empty) ⟨698991, 47, 46737⟩ Tree.empty))) ⟨702217, 24, 104748⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨703032, 91, 18309337344⟩ Tree.empty) ⟨724837, 23, 215586⟩ Tree.empty) ⟨732736, 25, 856⟩ (Tree.node (Tree.node Tree.empty ⟨741612, 26, 1772666381430807⟩ Tree.empty) ⟨746496, 48, 864⟩ Tree.empty)) ⟨755413, 55, 21361050796⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨759059, 34, 21781⟩ Tree.empty) ⟨762421, 49, 74960964⟩ Tree.empty) ⟨764086, 36, 220432469⟩ (Tree.node (Tree.node Tree.empty ⟨773111, 50, 382859⟩ Tree.empty) ⟨776106, 28, 14684⟩ Tree.empty))))

private def part183 : Tree :=
  (Tree.node part181 ⟨667489, 24, 817⟩ part182)

private def part184 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨881066, 43, 262361⟩ Tree.empty) ⟨881194, 80, 7712⟩ Tree.empty) ⟨882322, 47, 23483⟩ (Tree.node (Tree.node Tree.empty ⟨885481, 16, 941⟩ Tree.empty) ⟨885919, 24, 23612⟩ Tree.empty)) ⟨889249, 65, 943⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨890547, 37, 117961⟩ Tree.empty) ⟨894916, 23, 946⟩ Tree.empty) ⟨896186, 31, 5620831⟩ (Tree.node (Tree.node Tree.empty ⟨896218, 16, 118336⟩ Tree.empty) ⟨896809, 63, 947⟩ Tree.empty))) ⟨901594, 111, 149187⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨914936, 29, 36456⟩ Tree.empty) ⟨921074, 22, 11732⟩ Tree.empty) ⟨927369, 37, 963⟩ (Tree.node (Tree.node Tree.empty ⟨929296, 26, 964⟩ Tree.empty) ⟨933119, 26, 62037⟩ Tree.empty)) ⟨935811, 32, 75576038⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨957831, 55, 343649198656⟩ Tree.empty) ⟨958686, 44, 27081⟩ Tree.empty) ⟨961234, 28, 6850931⟩ (Tree.node (Tree.node Tree.empty ⟨964324, 60, 982⟩ Tree.empty) ⟨973711, 51, 123346⟩ Tree.empty))))

private def part185 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨977409, 35, 24716⟩ Tree.empty) ⟨978121, 42, 989⟩ Tree.empty) ⟨982081, 46, 991⟩ (Tree.node (Tree.node Tree.empty ⟨992494, 41, 24906⟩ Tree.empty) ⟨998711, 22, 4531⟩ Tree.empty)) ⟨998956, 104, 351616⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨999072, 40, 7692319⟩ Tree.empty) ⟨1005492, 30, 11211⟩ Tree.empty) ⟨1008694, 35, 10413⟩ (Tree.node (Tree.node Tree.empty ⟨1010546, 21, 1508411⟩ Tree.empty) ⟨1014946, 34, 11736⟩ Tree.empty))) ⟨1039908, 30, 231551239⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1045342, 32, 11431⟩ Tree.empty) ⟨1046541, 43, 9599559⟩ Tree.empty) ⟨1050836, 46, 11461⟩ (Tree.node (Tree.node Tree.empty ⟨1051106, 136, 1432809⟩ Tree.empty) ⟨1057788, 33, 1437356⟩ Tree.empty)) ⟨1057938, 26, 1437458⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1066613, 23, 645481⟩ Tree.empty) ⟨1068343, 74, 17538292⟩ Tree.empty) ⟨1069594, 52, 289071⟩ (Tree.node Tree.empty ⟨1070811, 45, 5174⟩ Tree.empty))))

private def part186 : Tree :=
  (Tree.node part184 ⟨974169, 88, 987⟩ part185)

private def part187 : Tree :=
  (Tree.node part183 ⟨781124, 33, 10393306239⟩ part186)

private def part188 : Tree :=
  (Tree.node part180 ⟨542056, 39, 145541⟩ part187)

private def part189 : Tree :=
  (Tree.node part173 ⟨296421, 31, 10839⟩ part188)

private def part190 : Tree :=
  (Tree.node part158 ⟨149187, 110, 2851903507086⟩ part189)

private def part191 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1074046, 65, 602947661⟩ Tree.empty) ⟨1077444, 52, 1038⟩ Tree.empty) ⟨1084314, 73, 130163⟩ (Tree.node (Tree.node Tree.empty ⟨1085371, 25, 11739⟩ Tree.empty) ⟨1086681, 30, 26061⟩ Tree.empty)) ⟨1089936, 55, 1044⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1117693, 44, 1477496⟩ Tree.empty) ⟨1117739, 61, 54317⟩ Tree.empty) ⟨1121443, 46, 36999311⟩ (Tree.node (Tree.node Tree.empty ⟨1121481, 55, 1059⟩ Tree.empty) ⟨1123532, 36, 132496⟩ Tree.empty))) ⟨1124613, 40, 37051569⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1124716, 20, 15346⟩ Tree.empty) ⟨1139066, 87, 667044⟩ Tree.empty) ⟨1149184, 37, 1072⟩ (Tree.node (Tree.node Tree.empty ⟨1152936, 63, 1530169⟩ Tree.empty) ⟨1164836, 35, 46469⟩ Tree.empty)) ⟨1168561, 56, 1081⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1168571, 36, 12086⟩ Tree.empty) ⟨1170787, 36, 189022711⟩ Tree.empty) ⟨1273281, 35, 151784⟩ (Tree.node (Tree.node Tree.empty ⟨1273486, 69, 50996⟩ Tree.empty) ⟨1273659, 59, 116472⟩ Tree.empty))))

private def part192 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1277784, 43, 1576070944⟩ Tree.empty) ⟨1280594, 31, 4562⟩ Tree.empty) ⟨1280921, 26, 8911⟩ (Tree.node (Tree.node Tree.empty ⟨1287337, 11, 222784⟩ Tree.empty) ⟨1290363, 108, 1468466⟩ Tree.empty)) ⟨1303039, 44, 87806052249⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1311056, 18, 103084⟩ Tree.empty) ⟨1328089, 40, 112769027721⟩ Tree.empty) ⟨1357416, 71, 372821⟩ (Tree.node (Tree.node Tree.empty ⟨1366561, 54, 1169⟩ Tree.empty) ⟨1371241, 30, 1171⟩ Tree.empty))) ⟨1373038, 44, 95027673⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1379563, 73, 458807832⟩ Tree.empty) ⟨1379873, 37, 29367⟩ Tree.empty) ⟨1405806, 39, 5541⟩ (Tree.node (Tree.node Tree.empty ⟨1429117, 50, 116899344⟩ Tree.empty) ⟨1430416, 29, 1196⟩ Tree.empty)) ⟨1432809, 135, 1197⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1437356, 32, 24012096⟩ Tree.empty) ⟨1437458, 25, 1520289⟩ Tree.empty) ⟨1443086, 31, 28227969⟩ (Tree.node (Tree.node Tree.empty ⟨1443296, 40, 54589⟩ Tree.empty) ⟨1451207, 33, 210445546⟩ Tree.empty))))

private def part193 : Tree :=
  (Tree.node part191 ⟨1274994, 68, 61088⟩ part192)

private def part194 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1461107, 27, 187306⟩ Tree.empty) ⟨1461441, 110, 2851903507086⟩ Tree.empty) ⟨1461599, 51, 43543⟩ (Tree.node (Tree.node Tree.empty ⟨1463361, 21, 8356⟩ Tree.empty) ⟨1468466, 107, 2431515346⟩ Tree.empty)) ⟨1472861, 38, 5039356⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1476809, 127, 67934⟩ Tree.empty) ⟨1477056, 30, 187439⟩ Tree.empty) ⟨1477496, 43, 339749⟩ (Tree.node (Tree.node Tree.empty ⟨1479336, 58, 3340156⟩ Tree.empty) ⟨1503932, 38, 13711⟩ Tree.empty))) ⟨1505781, 36, 279284⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1508411, 20, 44869⟩ Tree.empty) ⟨1510283, 50, 913269913⟩ Tree.empty) ⟨1510931, 27, 14709⟩ (Tree.node (Tree.node Tree.empty ⟨1514221, 28, 619020349⟩ Tree.empty) ⟨1520289, 24, 1233⟩ Tree.empty)) ⟨1520599, 52, 6054215582⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1527696, 34, 1236⟩ Tree.empty) ⟨1529786, 34, 110880169⟩ Tree.empty) ⟨1530169, 62, 1237⟩ (Tree.node (Tree.node Tree.empty ⟨1537073, 35, 3874336⟩ Tree.empty) ⟨1541416, 37, 1168571⟩ Tree.empty))))

private def part195 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1558294, 43, 676237⟩ Tree.empty) ⟨1562083, 40, 349339⟩ Tree.empty) ⟨1664546, 38, 100516619993⟩ (Tree.node (Tree.node Tree.empty ⟨1668541, 31, 74946⟩ Tree.empty) ⟨1692421, 28, 52214⟩ Tree.empty)) ⟨1692714, 32, 26429783⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1695966, 25, 9369721⟩ Tree.empty) ⟨1701591, 29, 72921⟩ Tree.empty) ⟨1710189, 28, 14621⟩ (Tree.node (Tree.node Tree.empty ⟨1713546, 41, 5035536⟩ Tree.empty) ⟨1717299, 25, 60368⟩ Tree.empty))) ⟨1739166, 29, 5571⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1739294, 36, 4612⟩ Tree.empty) ⟨1749199, 35, 42982⟩ Tree.empty) ⟨1755196, 38, 191008736⟩ (Tree.node (Tree.node Tree.empty ⟨1755471, 37, 3512598436⟩ Tree.empty) ⟨1755806, 72, 8169274291⟩ Tree.empty)) ⟨1756041, 33, 185259321⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1756096, 31, 5341247669⟩ Tree.empty) ⟨1756234, 73, 370413⟩ Tree.empty) ⟨1761481, 23, 199809⟩ (Tree.node (Tree.node Tree.empty ⟨1763941, 77, 232015542⟩ Tree.empty) ⟨1769944, 32, 371856⟩ Tree.empty))))

private def part196 : Tree :=
  (Tree.node part194 ⟨1546621, 33, 210445546⟩ part195)

private def part197 : Tree :=
  (Tree.node part193 ⟨1459241, 18, 8921⟩ part196)

private def part198 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1779286, 79, 583802244⟩ Tree.empty) ⟨1780996, 31, 3009239⟩ Tree.empty) ⟨1789934, 55, 14958⟩ (Tree.node (Tree.node Tree.empty ⟨1820549, 73, 177993⟩ Tree.empty) ⟨1826209, 45, 1117693⟩ Tree.empty)) ⟨1827096, 29, 5588496⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1827433, 111, 1117926431⟩ Tree.empty) ⟨1832198, 40, 46051444⟩ Tree.empty) ⟨1836156, 20, 51681⟩ (Tree.node (Tree.node Tree.empty ⟨1839284, 43, 75814⟩ Tree.empty) ⟨1841846, 15, 13689⟩ Tree.empty))) ⟨1847981, 69, 4449197⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1858986, 66, 123356⟩ Tree.empty) ⟨1864091, 53, 14721⟩ Tree.empty) ⟨1870249, 41, 3364603057⟩ (Tree.node (Tree.node Tree.empty ⟨1874336, 32, 76533⟩ Tree.empty) ⟨1898546, 102, 44812411⟩ Tree.empty)) ⟨1906097, 33, 42415558⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1910561, 24, 185831⟩ Tree.empty) ⟨1914071, 34, 8946081⟩ Tree.empty) ⟨1934159, 34, 242952364⟩ (Tree.node (Tree.node Tree.empty ⟨1934239, 26, 1772666381430807⟩ Tree.empty) ⟨1942406, 28, 51841⟩ Tree.empty))))

private def part199 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1945406, 30, 48232296⟩ Tree.empty) ⟨1952487, 22, 855036081⟩ Tree.empty) ⟨2446096, 22, 1564⟩ (Tree.node (Tree.node Tree.empty ⟨2451796, 44, 7161⟩ Tree.empty) ⟨2452356, 51, 1566⟩ Tree.empty)) ⟨2458346, 21, 2499561⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2458624, 24, 1568⟩ Tree.empty) ⟨2499561, 20, 1581⟩ Tree.empty) ⟨2566436, 49, 7169⟩ (Tree.node (Tree.node Tree.empty ⟨2573433, 32, 896186⟩ Tree.empty) ⟨2598087, 55, 25185286⟩ Tree.empty))) ⟨2598544, 32, 1612⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2629573, 86, 5067487⟩ Tree.empty) ⟨2648409, 34, 1906097⟩ Tree.empty) ⟨2649056, 41, 179369⟩ (Tree.node (Tree.node Tree.empty ⟨2680541, 45, 14071⟩ Tree.empty) ⟨2832489, 30, 1683⟩ Tree.empty)) ⟨2835856, 33, 1684⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2852721, 37, 1689⟩ Tree.empty) ⟨2882356, 25, 7191⟩ Tree.empty) ⟨2888971, 46, 38311⟩ (Tree.node (Tree.node Tree.empty ⟨2890596, 29, 389314⟩ Tree.empty) ⟨2910436, 50, 1706⟩ Tree.empty))))

private def part200 : Tree :=
  (Tree.node part198 ⟨1945221, 50, 2566436⟩ part199)

private def part201 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2912411, 28, 257974599744⟩ Tree.empty) ⟨2912418, 24, 1066613⟩ Tree.empty) ⟨2917168, 35, 4788921⟩ (Tree.node (Tree.node Tree.empty ⟨2929157, 47, 52230164977936⟩ Tree.empty) ⟨2949286, 51, 3354196413⟩ Tree.empty)) ⟨2965284, 25, 1722⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨3009239, 30, 16940584336⟩ Tree.empty) ⟨3013696, 16, 1736⟩ Tree.empty) ⟨3014557, 61, 217031⟩ (Tree.node (Tree.node Tree.empty ⟨3021836, 84, 135808042⟩ Tree.empty) ⟨3024121, 17, 1739⟩ Tree.empty))) ⟨3265249, 25, 1807⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨3279721, 31, 1811⟩ Tree.empty) ⟨3304833, 33, 45448⟩ Tree.empty) ⟨3305586, 53, 6562344⟩ (Tree.node (Tree.node Tree.empty ⟨3307699, 24, 16248961⟩ Tree.empty) ⟨3308746, 29, 12239⟩ Tree.empty)) ⟨3335541, 34, 129510321⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨3339296, 52, 2452356⟩ Tree.empty) ⟨3340156, 57, 4789611⟩ Tree.empty) ⟨3340369, 26, 63856081⟩ (Tree.node (Tree.node Tree.empty ⟨3347661, 25, 14080670244⟩ Tree.empty) ⟨3380797, 38, 1149184⟩ Tree.empty))))

private def part202 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨3458112, 96, 9298⟩ Tree.empty) ⟨3472711, 39, 104174⟩ Tree.empty) ⟨3480783, 15, 20859⟩ (Tree.node (Tree.node Tree.empty ⟨3490321, 58, 349111⟩ Tree.empty) ⟨3496536, 38, 927369⟩ Tree.empty)) ⟨3498943, 72, 8169274291⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨3636197, 38, 239289961⟩ Tree.empty) ⟨3874336, 34, 15512344⟩ Tree.empty) ⟨3901666, 25, 241630846⟩ (Tree.node (Tree.node Tree.empty ⟨3901836, 43, 57656⟩ Tree.empty) ⟨4449197, 68, 263664⟩ Tree.empty))) ⟨4477456, 7, 2116⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4490161, 37, 2119⟩ Tree.empty) ⟨4498982, 37, 118572⟩ Tree.empty) ⟨4511871, 35, 926715364⟩ (Tree.node (Tree.node Tree.empty ⟨4562111, 35, 2064248356⟩ Tree.empty) ⟨4584306, 34, 12291⟩ Tree.empty)) ⟨4632431, 43, 9878336482961⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4648336, 25, 2156⟩ Tree.empty) ⟨4651686, 26, 58919⟩ Tree.empty) ⟨4654858, 27, 269689⟩ (Tree.node Tree.empty ⟨4665456, 47, 279866⟩ Tree.empty))))

private def part203 : Tree :=
  (Tree.node part201 ⟨3389281, 31, 1841⟩ part202)

private def part204 : Tree :=
  (Tree.node part200 ⟨2912068, 42, 2083103343616⟩ part203)

private def part205 : Tree :=
  (Tree.node part197 ⟨1779098, 52, 46602046⟩ part204)

private def part206 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4669921, 31, 2161⟩ Tree.empty) ⟨4670546, 53, 90804036⟩ Tree.empty) ⟨4677732, 77, 61474⟩ (Tree.node (Tree.node Tree.empty ⟨4788921, 34, 39589⟩ Tree.empty) ⟨4789611, 56, 1121481⟩ Tree.empty)) ⟨4791721, 47, 2189⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4794684, 39, 3636197⟩ Tree.empty) ⟨4795224, 24, 10949⟩ Tree.empty) ⟨4804791, 23, 139946⟩ (Tree.node (Tree.node Tree.empty ⟨4809249, 22, 2193⟩ Tree.empty) ⟨4818084, 58, 44797⟩ Tree.empty))) ⟨4823369, 42, 28037⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4826809, 135, 2197⟩ Tree.empty) ⟨4835299, 32, 122924⟩ Tree.empty) ⟨4838944, 36, 54994⟩ (Tree.node (Tree.node Tree.empty ⟨4864609, 43, 123296⟩ Tree.empty) ⟨4866436, 49, 2206⟩ Tree.empty)) ⟨4870849, 28, 2207⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4879681, 24, 2209⟩ Tree.empty) ⟨4899312, 46, 24747⟩ Tree.empty) ⟨4914713, 26, 87460321⟩ (Tree.node (Tree.node Tree.empty ⟨4919982, 31, 33894684⟩ Tree.empty) ⟨4921689, 32, 277311⟩ Tree.empty))))

private def part207 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨4999696, 25, 2236⟩ Tree.empty) ⟨5031049, 22, 2243⟩ Tree.empty) ⟨5035536, 40, 2244⟩ (Tree.node (Tree.node Tree.empty ⟨5039356, 37, 151184⟩ Tree.empty) ⟨5067487, 85, 3021836⟩ Tree.empty)) ⟨5078124, 62, 3014557⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5196108, 27, 22931073⟩ Tree.empty) ⟨5212089, 18, 2283⟩ Tree.empty) ⟨5259363, 52, 548924431156⟩ (Tree.node (Tree.node Tree.empty ⟨5265214, 32, 38342⟩ Tree.empty) ⟨5271616, 22, 2296⟩ Tree.empty))) ⟨5308686, 18, 61873956⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5338346, 46, 1070811⟩ Tree.empty) ⟨5354596, 46, 2314⟩ Tree.empty) ⟨5357238, 77, 180825844⟩ (Tree.node (Tree.node Tree.empty ⟨5373124, 55, 2318⟩ Tree.empty) ⟨5412061, 38, 63792169⟩ Tree.empty)) ⟨5433561, 30, 2331⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5434187, 55, 16289296⟩ Tree.empty) ⟨5449162, 38, 652469⟩ Tree.empty) ⟨5463356, 106, 997913089936⟩ (Tree.node (Tree.node Tree.empty ⟨5465174, 28, 1461107⟩ Tree.empty) ⟨5467673, 111, 1461441⟩ Tree.empty))))

private def part208 : Tree :=
  (Tree.node part206 ⟨4977781, 34, 16535466⟩ part207)

private def part209 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5588496, 28, 2364⟩ Tree.empty) ⟨5589671, 49, 10161⟩ Tree.empty) ⟨5597956, 24, 2366⟩ (Tree.node (Tree.node Tree.empty ⟨5620831, 30, 29741⟩ Tree.empty) ⟨5645194, 113, 952092736⟩ Tree.empty)) ⟨5671707, 22, 5680771796⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5702932, 25, 667489⟩ Tree.empty) ⟨5760846, 50, 52411692096⟩ Tree.empty) ⟨5764357, 28, 66878586865171⟩ (Tree.node (Tree.node Tree.empty ⟨5801249, 23, 100807⟩ Tree.empty) ⟨5837056, 49, 2416⟩ Tree.empty))) ⟨5839244, 51, 1510283⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5851561, 59, 2419⟩ Tree.empty) ⟨5858974, 36, 2917168⟩ Tree.empty) ⟨6506186, 31, 10206⟩ (Tree.node (Tree.node Tree.empty ⟨6507786, 56, 12369⟩ Tree.empty) ⟨6540356, 30, 7441⟩ Tree.empty)) ⟨6555239, 22, 7442⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨6562344, 52, 548924431156⟩ Tree.empty) ⟨6605962, 34, 1546621⟩ Tree.empty) ⟨6639856, 33, 7733961⟩ (Tree.node (Tree.node Tree.empty ⟨6748317, 28, 257974599744⟩ Tree.empty) ⟨6847657, 40, 542056⟩ Tree.empty))))

private def part210 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨6851666, 46, 30571⟩ Tree.empty) ⟨6901711, 44, 231526656⟩ Tree.empty) ⟨6977169, 39, 666737⟩ (Tree.node (Tree.node Tree.empty ⟨6989741, 23, 5031049⟩ Tree.empty) ⟨7134241, 19, 2671⟩ Tree.empty)) ⟨7137236, 33, 7481⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨7151061, 22, 855036081⟩ Tree.empty) ⟨7180871, 59, 10239⟩ Tree.empty) ⟨7186874, 26, 1772666381430807⟩ (Tree.node (Tree.node Tree.empty ⟨7214596, 49, 2686⟩ Tree.empty) ⟨7227044, 45, 7487⟩ Tree.empty))) ⟨7234044, 48, 2929157⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨7246864, 27, 2692⟩ Tree.empty) ⟨7327849, 23, 2707⟩ Tree.empty) ⟨7340344, 33, 668711438⟩ (Tree.node (Tree.node Tree.empty ⟨7382089, 53, 2717⟩ Tree.empty) ⟨7399039, 56, 58108⟩ Tree.empty)) ⟨7401546, 34, 36411⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨7524049, 29, 2743⟩ Tree.empty) ⟨7552959, 38, 890547⟩ Tree.empty) ⟨7573369, 59, 12412⟩ (Tree.node Tree.empty ⟨7637183, 33, 9278116⟩ Tree.empty))))

private def part211 : Tree :=
  (Tree.node part209 ⟨6850931, 27, 186546⟩ part210)

private def part212 : Tree :=
  (Tree.node part208 ⟨5574321, 90, 2361⟩ part211)

private def part213 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨7692319, 39, 9574598⟩ Tree.empty) ⟨7723944, 25, 702217⟩ Tree.empty) ⟨7733961, 32, 2781⟩ (Tree.node (Tree.node Tree.empty ⟨7757341, 41, 48811049⟩ Tree.empty) ⟨7761796, 40, 2786⟩ Tree.empty)) ⟨7789681, 38, 2791⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨7792366, 52, 46602046⟩ Tree.empty) ⟨7807408, 57, 75597794⟩ Tree.empty) ⟨8335221, 51, 202061⟩ (Tree.node (Tree.node Tree.empty ⟨8352846, 30, 139121⟩ Tree.empty) ⟨8415536, 27, 3340369⟩ Tree.empty))) ⟨8457749, 21, 296807⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨8482331, 39, 813796116⟩ Tree.empty) ⟨8493119, 35, 44838⟩ Tree.empty) ⟨8495406, 37, 364336⟩ (Tree.node (Tree.node Tree.empty ⟨8497971, 55, 1366561⟩ Tree.empty) ⟨8507169, 61, 311239⟩ Tree.empty)) ⟨8574734, 28, 37613661⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8577107, 28, 7246864⟩ Tree.empty) ⟨8583936, 56, 957831⟩ Tree.empty) ⟨8592207, 57, 2126685456⟩ (Tree.node (Tree.node Tree.empty ⟨8779369, 38, 2963⟩ Tree.empty) ⟨8785296, 34, 2964⟩ Tree.empty))))

private def part214 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨8826841, 14, 2971⟩ Tree.empty) ⟨8851839, 31, 44842⟩ Tree.empty) ⟨8854198, 39, 7789681⟩ (Tree.node (Tree.node Tree.empty ⟨8874966, 22, 80959109⟩ Tree.empty) ⟨8902844, 38, 139671742⟩ Tree.empty)) ⟨8926671, 29, 2912411⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨8926864, 53, 45593742933⟩ Tree.empty) ⟨8933611, 44, 233508961⟩ Tree.empty) ⟨8934121, 28, 2989⟩ (Tree.node (Tree.node Tree.empty ⟨8946081, 33, 2991⟩ Tree.empty) ⟨8952064, 113, 2992⟩ Tree.empty))) ⟨8964036, 30, 2994⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨8977349, 35, 14293⟩ Tree.empty) ⟨9090546, 57, 6507786⟩ Tree.empty) ⟨9186241, 43, 55546⟩ (Tree.node (Tree.node Tree.empty ⟨9195491, 50, 386592671⟩ Tree.empty) ⟨9278116, 32, 3046⟩ Tree.empty)) ⟨9366787, 58, 437966224988⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨9369721, 24, 3061⟩ Tree.empty) ⟨9497864, 34, 155183⟩ Tree.empty) ⟨9520844, 35, 14312⟩ (Tree.node (Tree.node Tree.empty ⟨9529569, 31, 3087⟩ Tree.empty) ⟨9554281, 21, 3091⟩ Tree.empty))))

private def part215 : Tree :=
  (Tree.node part213 ⟨8803089, 30, 2967⟩ part214)

private def part216 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨9574598, 38, 1755471⟩ Tree.empty) ⟨9599559, 42, 9682236⟩ Tree.empty) ⟨9599656, 30, 151931233711⟩ (Tree.node (Tree.node Tree.empty ⟨9647739, 21, 21192⟩ Tree.empty) ⟨9649123, 37, 2782992717⟩ Tree.empty)) ⟨9682236, 41, 1562083⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨9718741, 50, 309296⟩ Tree.empty) ⟨9755964, 46, 17468741⟩ Tree.empty) ⟨9756246, 34, 10364⟩ (Tree.node (Tree.node Tree.empty ⟨9759246, 23, 1952487⟩ Tree.empty) ⟨12234186, 34, 110880169⟩ Tree.empty))) ⟨12289668, 47, 4899312⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨12632869, 44, 39738⟩ Tree.empty) ⟨12789616, 39, 124949287⟩ Tree.empty) ⟨12866731, 35, 38441⟩ (Tree.node (Tree.node Tree.empty ⟨13038541, 28, 40371⟩ Tree.empty) ⟨13074214, 60, 5615148717⟩ Tree.empty)) ⟨13124046, 61, 13074214⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨13623543, 42, 2187464716⟩ Tree.empty) ⟨13630987, 32, 22915020531⟩ Tree.empty) ⟨14243586, 94, 280406⟩ (Tree.node (Tree.node Tree.empty ⟨14257156, 63, 279534⟩ Tree.empty) ⟨14558619, 69, 38463⟩ Tree.empty))))

private def part217 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨15186062, 39, 43569⟩ Tree.empty) ⟨15358561, 46, 3919⟩ Tree.empty) ⟨15461581, 33, 387381124⟩ (Tree.node (Tree.node Tree.empty ⟨15492096, 47, 3936⟩ Tree.empty) ⟨15512344, 33, 26382187⟩ Tree.empty)) ⟨15521859, 17, 683714⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨16166556, 32, 19130291⟩ Tree.empty) ⟨16248961, 23, 4031⟩ Tree.empty) ⟨16289296, 54, 4036⟩ (Tree.node (Tree.node Tree.empty ⟨16366621, 45, 27364⟩ Tree.empty) ⟨16527114, 31, 6540356⟩ Tree.empty))) ⟨16535466, 33, 28414711⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨16587109, 32, 3557381047⟩ Tree.empty) ⟨16711744, 24, 4088⟩ Tree.empty) ⟨16760836, 29, 4094⟩ (Tree.node (Tree.node Tree.empty ⟨16777216, 12, 4096⟩ Tree.empty) ⟨16949866, 43, 121793296⟩ Tree.empty)) ⟨17014546, 64, 1152936⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨17286223, 33, 2598544⟩ Tree.empty) ⟨17405584, 39, 4172⟩ Tree.empty) ⟨17468741, 45, 61449921⟩ (Tree.node Tree.empty ⟨17474186, 81, 296081⟩ Tree.empty))))

private def part218 : Tree :=
  (Tree.node part216 ⟨14790624, 23, 42998⟩ part217)

private def part219 : Tree :=
  (Tree.node part215 ⟨9572836, 21, 3094⟩ part218)

private def part220 : Tree :=
  (Tree.node part212 ⟨7692092, 32, 1780996⟩ part219)

private def part221 : Tree :=
  (Tree.node part205 ⟨4666656, 51, 292909⟩ part220)

private def part222 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨17538292, 73, 204486054991⟩ Tree.empty) ⟨18468586, 77, 180825844⟩ Tree.empty) ⟨18870336, 41, 4344⟩ (Tree.node (Tree.node Tree.empty ⟨18941684, 30, 139822⟩ Tree.empty) ⟨18968569, 34, 1057788⟩ Tree.empty)) ⟨18974736, 25, 4356⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨19130291, 31, 65586674⟩ Tree.empty) ⟨22477081, 43, 4741⟩ Tree.empty) ⟨22931073, 26, 119716⟩ (Tree.node (Tree.node Tree.empty ⟨22932839, 20, 266423227914725931⟩ Tree.empty) ⟨22961594, 42, 192063⟩ Tree.empty))) ⟨23242491, 24, 114921⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨23396569, 23, 4837⟩ Tree.empty) ⟨23965474, 37, 58668⟩ Tree.empty) ⟨24012096, 31, 5955054561⟩ (Tree.node (Tree.node Tree.empty ⟨24133598, 32, 3279721⟩ Tree.empty) ⟨24364096, 132, 4936⟩ Tree.empty)) ⟨24760463, 30, 618467161⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨24837099, 44, 73457⟩ Tree.empty) ⟨25185286, 54, 113299⟩ Tree.empty) ⟨25273586, 23, 138969⟩ (Tree.node (Tree.node Tree.empty ⟨26382187, 32, 8851839⟩ Tree.empty) ⟨26401233, 60, 7180871⟩ Tree.empty))))

private def part223 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨26507361, 29, 139801606⟩ Tree.empty) ⟨26522794, 45, 308612⟩ Tree.empty) ⟨26718561, 27, 5169⟩ (Tree.node (Tree.node Tree.empty ⟨26739241, 24, 5171⟩ Tree.empty) ⟨26793673, 49, 7234044⟩ Tree.empty)) ⟨26853124, 65, 5182⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨26863489, 38, 5183⟩ Tree.empty) ⟨26910874, 46, 4531155221⟩ Tree.empty) ⟨27133681, 57, 5209⟩ (Tree.node (Tree.node Tree.empty ⟨27318661, 38, 17665599744⟩ Tree.empty) ⟨27833939, 31, 1005492⟩ Tree.empty))) ⟨27847873, 36, 36874916⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨27913363, 27, 295346⟩ Tree.empty) ⟨27913468, 28, 257974599744⟩ Tree.empty) ⟨27941796, 41, 5286⟩ (Tree.node (Tree.node Tree.empty ⟨28024997, 19, 295936⟩ Tree.empty) ⟨28069671, 55, 337339⟩ Tree.empty)) ⟨28227969, 30, 5313⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨28414711, 32, 1280594⟩ Tree.empty) ⟨28419561, 75, 5331⟩ Tree.empty) ⟨28420324, 29, 5764357⟩ (Tree.node (Tree.node Tree.empty ⟨28495211, 31, 35344⟩ Tree.empty) ⟨28826161, 28, 5369⟩ Tree.empty))))

private def part224 : Tree :=
  (Tree.node part222 ⟨26429783, 31, 36680624⟩ part223)

private def part225 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨31978987, 29, 185782⟩ Tree.empty) ⟨32696436, 39, 8779369⟩ Tree.empty) ⟨32807096, 34, 272939⟩ (Tree.node (Tree.node Tree.empty ⟨33168106, 23, 7151061⟩ Tree.empty) ⟨33718744, 38, 75607950961⟩ Tree.empty)) ⟨33894684, 30, 6837005355226596⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨34585231, 42, 119886046⟩ Tree.empty) ⟨35648286, 30, 68369⟩ Tree.empty) ⟨35664784, 25, 5972⟩ (Tree.node (Tree.node Tree.empty ⟨36457444, 54, 6038⟩ Tree.empty) ⟨36463573, 42, 18870336⟩ Tree.empty))) ⟨36632671, 27, 22911⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨36680624, 30, 233932⟩ Tree.empty) ⟨36874916, 35, 759059⟩ Tree.empty) ⟨36999311, 45, 22919⟩ (Tree.node (Tree.node Tree.empty ⟨37051569, 39, 6087⟩ Tree.empty) ⟨37613661, 27, 310249⟩ Tree.empty)) ⟨37726186, 57, 8583936⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨38390416, 32, 6196⟩ Tree.empty) ⟨38795931, 36, 45036709041⟩ Tree.empty) ⟨41552738, 41, 8996024819843⟩ (Tree.node (Tree.node Tree.empty ⟨41710939, 122, 43859343⟩ Tree.empty) ⟨41926556, 129, 44666⟩ Tree.empty))))

private def part226 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨42415558, 32, 45509034⟩ Tree.empty) ⟨42457824, 28, 383107⟩ Tree.empty) ⟨43480471, 60, 5851561⟩ (Tree.node (Tree.node Tree.empty ⟨43859343, 121, 231385473⟩ Tree.empty) ⟨43873592, 47, 15358561⟩ Tree.empty)) ⟨44259286, 40, 27869⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨44368321, 51, 773111⟩ Tree.empty) ⟨44712341, 26, 1717299⟩ Tree.empty) ⟨44812411, 101, 274744⟩ (Tree.node (Tree.node Tree.empty ⟨45509034, 31, 90699004847⟩ Tree.empty) ⟨46051444, 39, 1771483921⟩ Tree.empty))) ⟨46310796, 33, 1692714⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨46602046, 51, 27911⟩ Tree.empty) ⟨46667714, 39, 72842811⟩ Tree.empty) ⟨47529686, 45, 311794⟩ (Tree.node (Tree.node Tree.empty ⟨47637319, 47, 273413⟩ Tree.empty) ⟨47774749, 53, 27932⟩ Tree.empty)) ⟨48232296, 29, 28826161⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨48402087, 15, 2126764791⟩ Tree.empty) ⟨48811049, 40, 44743⟩ Tree.empty) ⟨61449921, 44, 7839⟩ (Tree.node (Tree.node Tree.empty ⟨61621872, 18, 196249⟩ Tree.empty) ⟨61716736, 33, 7856⟩ Tree.empty))))

private def part227 : Tree :=
  (Tree.node part225 ⟨42336471, 40, 32696436⟩ part226)

private def part228 : Tree :=
  (Tree.node part224 ⟨29278921, 31, 5411⟩ part227)

private def part229 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨63465199, 25, 121682961⟩ Tree.empty) ⟨63792169, 37, 7987⟩ Tree.empty) ⟨63856081, 25, 7991⟩ (Tree.node (Tree.node Tree.empty ⟨63945839, 25, 35842⟩ Tree.empty) ⟨65028096, 24, 8064⟩ Tree.empty)) ⟨65586674, 30, 202464⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨66015599, 63, 5078124⟩ Tree.empty) ⟨70926436, 23, 131590366⟩ Tree.empty) ⟨71639296, 28, 8464⟩ (Tree.node (Tree.node Tree.empty ⟨72777961, 34, 8531⟩ Tree.empty) ⟨72811621, 51, 61114⟩ Tree.empty))) ⟨72842811, 38, 42674⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨72880369, 46, 8537⟩ Tree.empty) ⟨73046833, 75, 1068343⟩ Tree.empty) ⟨73342096, 34, 8564⟩ (Tree.node (Tree.node Tree.empty ⟨73959312, 31, 214999⟩ Tree.empty) ⟨74960964, 48, 8658⟩ Tree.empty)) ⟨75186241, 29, 8671⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨75576038, 31, 1086681⟩ Tree.empty) ⟨75597794, 56, 5434187⟩ Tree.empty) ⟨75968656, 47, 8716⟩ (Tree.node (Tree.node Tree.empty ⟨80959109, 21, 1124716⟩ Tree.empty) ⟨82686186, 28, 131044⟩ Tree.empty))))

private def part230 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨83349341, 50, 70471⟩ Tree.empty) ⟨84492864, 28, 9192⟩ Tree.empty) ⟨84661586, 50, 116899344⟩ (Tree.node (Tree.node Tree.empty ⟨84897796, 29, 9214⟩ Tree.empty) ⟨87460321, 25, 296611⟩ Tree.empty)) ⟨90804036, 52, 5839244⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨95027673, 43, 13623543⟩ Tree.empty) ⟨110335869, 48, 45874717317⟩ Tree.empty) ⟨110880169, 33, 38390416⟩ (Tree.node (Tree.node Tree.empty ⟨111239092, 66, 1842484107⟩ Tree.empty) ⟨115773688, 44, 376704916411⟩ Tree.empty))) ⟨115817491, 41, 7761796⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨116359369, 38, 10787⟩ Tree.empty) ⟨116510436, 98, 10794⟩ Tree.empty) ⟨116899344, 49, 10812⟩ (Tree.node (Tree.node Tree.empty ⟨119886046, 41, 44259286⟩ Tree.empty) ⟨121682961, 24, 11031⟩ Tree.empty)) ⟨121793296, 42, 11036⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨122569609, 58, 37726186⟩ Tree.empty) ⟨123632161, 46, 11119⟩ Tree.empty) ⟨124746561, 50, 11169⟩ (Tree.node (Tree.node Tree.empty ⟨124949287, 38, 23965474⟩ Tree.empty) ⟨129510321, 33, 1769944⟩ Tree.empty))))

private def part231 : Tree :=
  (Tree.node part229 ⟨83067461, 53, 70469⟩ part230)

private def part232 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨134119561, 63, 11581⟩ Tree.empty) ⟨135808042, 83, 130292⟩ Tree.empty) ⟨136246436, 24, 5801249⟩ (Tree.node (Tree.node Tree.empty ⟨139405249, 48, 11807⟩ Tree.empty) ⟨139452481, 27, 11809⟩ Tree.empty)) ⟨139671742, 37, 295457⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨139739966, 39, 3645414221⟩ Tree.empty) ⟨139801606, 28, 660969⟩ Tree.empty) ⟨140351409, 21, 11847⟩ (Tree.node (Tree.node Tree.empty ⟨144115188, 13, 16777216⟩ Tree.empty) ⟨145974724, 131, 12082⟩ Tree.empty))) ⟨146192281, 41, 12091⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨161946731, 53, 37184⟩ Tree.empty) ⟨163419546, 39, 231557089⟩ Tree.empty) ⟨165921594, 70, 51062⟩ (Tree.node (Tree.node Tree.empty ⟨168865238, 53, 90804036⟩ Tree.empty) ⟨170802496, 38, 140364⟩ Tree.empty)) ⟨170964871, 44, 1277784⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨171449944, 37, 6000981156⟩ Tree.empty) ⟨171476741, 43, 237498921⟩ Tree.empty) ⟨180335541, 36, 5999192924⟩ (Tree.node (Tree.node Tree.empty ⟨180825844, 76, 37437⟩ Tree.empty) ⟨183026586, 30, 191844⟩ Tree.empty))))

private def part233 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨183574317, 46, 338724⟩ Tree.empty) ⟨185259321, 32, 13611⟩ Tree.empty) ⟨189022711, 35, 18206402844⟩ (Tree.node (Tree.node Tree.empty ⟨191008736, 37, 38795931⟩ Tree.empty) ⟨192835484, 29, 221787181⟩ Tree.empty)) ⟨195195547, 23, 349281⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨207644706, 29, 27913468⟩ Tree.empty) ⟨207992424, 99, 99868⟩ Tree.empty) ⟨208902792, 58, 4860738961⟩ (Tree.node (Tree.node Tree.empty ⟨210445546, 32, 844660286⟩ Tree.empty) ⟨210515224, 24, 273378396736⟩ Tree.empty))) ⟨211615209, 23, 14547⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨212855608, 26, 63465199⟩ Tree.empty) ⟨217385536, 44, 14744⟩ Tree.empty) ⟨220432469, 35, 71437⟩ (Tree.node (Tree.node Tree.empty ⟨221787181, 28, 1953020291⟩ Tree.empty) ⟨222546724, 47, 14918⟩ Tree.empty)) ⟨222576561, 31, 14919⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨222636241, 40, 14921⟩ Tree.empty) ⟨229271046, 21, 136161⟩ Tree.empty) ⟨231093741, 50, 762421⟩ (Tree.node Tree.empty ⟨231385473, 120, 380284⟩ Tree.empty))))

private def part234 : Tree :=
  (Tree.node part232 ⟨183358681, 26, 13541⟩ part233)

private def part235 : Tree :=
  (Tree.node part231 ⟨131590366, 22, 229271046⟩ part234)

private def part236 : Tree :=
  (Tree.node part228 ⟨61873956, 17, 7866⟩ part235)

private def part237 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨231551239, 29, 6748317⟩ Tree.empty) ⟨231557089, 38, 15217⟩ Tree.empty) ⟨232015542, 76, 73046833⟩ (Tree.node (Tree.node Tree.empty ⟨233508961, 43, 15281⟩ Tree.empty) ⟨237498921, 42, 15411⟩ Tree.empty)) ⟨239289961, 37, 15469⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨240037249, 26, 5702932⟩ Tree.empty) ⟨241274686, 37, 1739294⟩ Tree.empty) ⟨241398369, 39, 15537⟩ (Tree.node (Tree.node Tree.empty ⟨241630846, 24, 70926436⟩ Tree.empty) ⟨242144721, 40, 15561⟩ Tree.empty))) ⟨242918043, 47, 232149038996777841⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨242952364, 33, 2573433⟩ Tree.empty) ⟨243191549, 30, 77973⟩ Tree.empty) ⟨307168081, 48, 698991⟩ (Tree.node (Tree.node Tree.empty ⟨317162287, 35, 4977781⟩ Tree.empty) ⟨327635411, 41, 202372⟩ Tree.empty)) ⟨384723432, 45, 2451796⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨386466734, 49, 307168081⟩ Tree.empty) ⟨386592671, 49, 491549⟩ Tree.empty) ⟨387381124, 32, 19682⟩ (Tree.node (Tree.node Tree.empty ⟨387420489, 28, 19683⟩ Tree.empty) ⟨408742972, 57, 72215511116841⟩ Tree.empty))))

private def part238 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨458807832, 72, 107099⟩ Tree.empty) ⟨466387216, 47, 21596⟩ Tree.empty) ⟨481818471, 45, 358686⟩ (Tree.node (Tree.node Tree.empty ⟨569656124, 28, 494682⟩ Tree.empty) ⟨573984366, 32, 137421⟩ Tree.empty)) ⟨575184289, 25, 23983⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨583802244, 78, 24162⟩ Tree.empty) ⟨602947661, 64, 3514948369⟩ Tree.empty) ⟨614201239, 34, 176442⟩ (Tree.node (Tree.node Tree.empty ⟨614554124, 33, 176443⟩ Tree.empty) ⟨618467161, 29, 24869⟩ Tree.empty))) ⟨619020349, 27, 183358681⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨622129716, 47, 52230164977936⟩ Tree.empty) ⟨668711438, 32, 14117065511059⟩ Tree.empty) ⟨697847931, 30, 4614827056⟩ (Tree.node (Tree.node Tree.empty ⟨813796116, 38, 2852721⟩ Tree.empty) ⟨844660286, 31, 114244⟩ Tree.empty)) ⟨855036081, 21, 29241⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨894488464, 28, 29908⟩ Tree.empty) ⟨900920461, 48, 260844⟩ Tree.empty) ⟨901082794, 52, 120214167908⟩ (Tree.node (Tree.node Tree.empty ⟨913269913, 49, 17543442169964⟩ Tree.empty) ⟨926715364, 34, 30442⟩ Tree.empty))))

private def part239 : Tree :=
  (Tree.node part237 ⟨424817336, 31, 1945406⟩ part238)

private def part240 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1037848374, 28, 27913363⟩ Tree.empty) ⟨1113262124, 109, 1290363⟩ Tree.empty) ⟨1116348961, 64, 14257156⟩ (Tree.node (Tree.node Tree.empty ⟨1117926431, 110, 1113262124⟩ Tree.empty) ⟨1214601471, 35, 239060487019561⟩ Tree.empty)) ⟨1535699344, 50, 39188⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨1558418041, 35, 1914071⟩ Tree.empty) ⟨1576070944, 42, 992494⟩ Tree.empty) ⟨1579216606, 45, 24837099⟩ (Tree.node (Tree.node Tree.empty ⟨1627941737, 36, 1008694⟩ Tree.empty) ⟨1771483921, 38, 42089⟩ Tree.empty))) ⟨1842484107, 65, 41326929356⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨1867764333, 38, 4498982⟩ Tree.empty) ⟨1874585873, 39, 5412061⟩ Tree.empty) ⟨1898170624, 44, 43568⟩ (Tree.node (Tree.node Tree.empty ⟨1953020291, 27, 180196⟩ Tree.empty) ⟨2064248356, 34, 45434⟩ Tree.empty)) ⟨2122168489, 41, 46067⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨2126685456, 56, 46116⟩ Tree.empty) ⟨2126764791, 14, 144115188⟩ Tree.empty) ⟨2187464716, 41, 242144721⟩ (Tree.node (Tree.node Tree.empty ⟨2431515346, 106, 997913089936⟩ Tree.empty) ⟨2782992717, 36, 4562111⟩ Tree.empty))))

private def part241 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨2993621796, 32, 54714⟩ Tree.empty) ⟨3000957961, 33, 54781⟩ Tree.empty) ⟨3016373359, 45, 1373038⟩ (Tree.node (Tree.node Tree.empty ⟨3020821444, 95, 54962⟩ Tree.empty) ⟨3140593681, 74, 56041⟩ Tree.empty)) ⟨3342458596, 67, 57814⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨3354196413, 50, 73848085467412⟩ Tree.empty) ⟨3364603057, 40, 8854198⟩ Tree.empty) ⟨3403788964, 26, 58342⟩ (Tree.node (Tree.node Tree.empty ⟨3412849664, 81, 292098⟩ Tree.empty) ⟨3510679374, 39, 1503932⟩ Tree.empty))) ⟨3512598436, 36, 527419⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨3514948369, 63, 59287⟩ Tree.empty) ⟨3557381047, 31, 90699004847⟩ Tree.empty) ⟨3645414221, 38, 241274686⟩ (Tree.node (Tree.node Tree.empty ⟨3998730621, 137, 309114⟩ Tree.empty) ⟨4334951571, 70, 1273486⟩ Tree.empty)) ⟨4531155221, 45, 355811⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨4614827056, 29, 42457824⟩ Tree.empty) ⟨4860738961, 57, 69719⟩ Tree.empty) ⟨4878463716, 27, 69846⟩ (Tree.node Tree.empty ⟨5341247669, 30, 1827096⟩ Tree.empty))))

private def part242 : Tree :=
  (Tree.node part240 ⟨2819057787, 27, 265474⟩ part241)

private def part243 : Tree :=
  (Tree.node part239 ⟨952092736, 112, 30856⟩ part242)

private def part244 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨5464054042, 70, 1847981⟩ Tree.empty) ⟨5484972667, 71, 5464054042⟩ Tree.empty) ⟨5615148717, 59, 9366787⟩ (Tree.node (Tree.node Tree.empty ⟨5680771796, 21, 22932839⟩ Tree.empty) ⟨5748824041, 18, 75821⟩ Tree.empty)) ⟨5804210589, 30, 6837005355226596⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨5955054561, 30, 77169⟩ Tree.empty) ⟨5999192924, 35, 357868⟩ Tree.empty) ⟨6000981156, 36, 77466⟩ (Tree.node (Tree.node Tree.empty ⟨6042108361, 71, 77731⟩ Tree.empty) ⟨6050661796, 71, 77786⟩ Tree.empty))) ⟨6054215582, 51, 1945221⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨7751367236, 33, 4921689⟩ Tree.empty) ⟨8169274291, 71, 4334951571⟩ Tree.empty) ⟨9128388344, 32, 73959312⟩ (Tree.node (Tree.node Tree.empty ⟨10393306239, 32, 28495211⟩ Tree.empty) ⟨10710676481, 32, 14117065511059⟩ Tree.empty)) ⟨11618899681, 40, 107791⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨14080670244, 24, 118662⟩ Tree.empty) ⟨15232395969, 38, 1379873⟩ Tree.empty) ⟨16940584336, 29, 130156⟩ (Tree.node (Tree.node Tree.empty ⟨17474090348, 38, 660948⟩ Tree.empty) ⟨17506465344, 108, 132312⟩ Tree.empty))))

private def part245 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨18206402844, 34, 3000957961⟩ Tree.empty) ⟨18309337344, 90, 135312⟩ Tree.empty) ⟨19944243421, 38, 4490161⟩ (Tree.node (Tree.node Tree.empty ⟨20574056056, 59, 4818084⟩ Tree.empty) ⟨21361050796, 54, 7382089⟩ Tree.empty)) ⟨21913021436, 25, 885919⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨22915020531, 31, 243191549⟩ Tree.empty) ⟨23547561086, 32, 573344⟩ Tree.empty) ⟨38459671169, 59, 122569609⟩ (Tree.node (Tree.node Tree.empty ⟨41326929356, 64, 896809⟩ Tree.empty) ⟨44494839844, 41, 210938⟩ Tree.empty))) ⟨44758902969, 28, 211563⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨45036709041, 35, 1527696⟩ Tree.empty) ⟨45495183616, 46, 213296⟩ Tree.empty) ⟨45593742933, 52, 740542889711⟩ (Tree.node (Tree.node Tree.empty ⟨45874717317, 47, 5354596⟩ Tree.empty) ⟨46132166656, 25, 214784⟩ Tree.empty)) ⟨52411692096, 49, 228936⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨54126761848, 25, 65028096⟩ Tree.empty) ⟨59730038981, 78, 1763941⟩ Tree.empty) ⟨72358026697, 30, 75186241⟩ (Tree.node (Tree.node Tree.empty ⟨74899787462, 96, 3020821444⟩ Tree.empty) ⟨75607950961, 37, 274969⟩ Tree.empty))))

private def part246 : Tree :=
  (Tree.node part244 ⟨17665599744, 37, 132912⟩ part245)

private def part247 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨87806052249, 43, 2912068⟩ Tree.empty) ⟨90071823286, 29, 894488464⟩ Tree.empty) ⟨90699004847, 30, 588208505366⟩ (Tree.node (Tree.node Tree.empty ⟨100516619993, 37, 27847873⟩ Tree.empty) ⟨103502558931, 36, 1558418041⟩ Tree.empty)) ⟨105845276248, 138, 3998730621⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨112741677956, 25, 26739241⟩ Tree.empty) ⟨112769027721, 39, 335811⟩ Tree.empty) ⟨120214167908, 51, 84661586⟩ (Tree.node (Tree.node Tree.empty ⟨133642156041, 50, 365571⟩ Tree.empty) ⟨151185117319, 35, 6605962⟩ Tree.empty))) ⟨151931233711, 29, 44758902969⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨204486054991, 72, 6050661796⟩ Tree.empty) ⟨257974599744, 27, 507912⟩ Tree.empty) ⟨273378396736, 23, 522856⟩ (Tree.node (Tree.node Tree.empty ⟨343649198656, 54, 586216⟩ Tree.empty) ⟨376704916411, 43, 4823369⟩ Tree.empty)) ⟨425966380921, 115, 652661⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨437966224988, 57, 7399039⟩ Tree.empty) ⟨504535054313, 31, 5804210589⟩ Tree.empty) ⟨548924431156, 51, 83349341⟩ (Tree.node (Tree.node Tree.empty ⟨588208505366, 29, 8574734⟩ Tree.empty) ⟨740542889711, 51, 1535699344⟩ Tree.empty))))

private def part248 : Tree :=
  (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨997913089936, 105, 998956⟩ Tree.empty) ⟨1356899481122, 37, 1627941737⟩ Tree.empty) ⟨2083103343616, 41, 1443296⟩ (Tree.node (Tree.node Tree.empty ⟨2129384296081, 19, 1459241⟩ Tree.empty) ⟨2851903507086, 109, 17506465344⟩ Tree.empty)) ⟨8996024819843, 40, 1874585873⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨9878336482961, 42, 146192281⟩ Tree.empty) ⟨14117065511059, 31, 72358026697⟩ Tree.empty) ⟨17543442169964, 48, 43873592⟩ (Tree.node (Tree.node Tree.empty ⟨52230164977936, 46, 7227044⟩ Tree.empty) ⟨66878586865171, 27, 3403788964⟩ Tree.empty))) ⟨71949939193561, 40, 8482331⟩ (Tree.node (Tree.node (Tree.node (Tree.node Tree.empty ⟨72215511116841, 56, 8497971⟩ Tree.empty) ⟨73848085467412, 49, 59009175614949849⟩ Tree.empty) ⟨239060487019561, 34, 15461581⟩ (Tree.node (Tree.node Tree.empty ⟨1772666381430807, 25, 210515224⟩ Tree.empty) ⟨1856609686274221, 32, 222576561⟩ Tree.empty)) ⟨3808955502493696, 34, 61716736⟩ (Tree.node (Tree.node (Tree.node Tree.empty ⟨6837005355226596, 29, 82686186⟩ Tree.empty) ⟨59009175614949849, 48, 242918043⟩ Tree.empty) ⟨232149038996777841, 46, 481818471⟩ (Tree.node Tree.empty ⟨266423227914725931, 19, 5748824041⟩ Tree.empty))))

private def part249 : Tree :=
  (Tree.node part247 ⟨994618104569, 97, 74899787462⟩ part248)

private def part250 : Tree :=
  (Tree.node part246 ⟨83982301209, 46, 289797⟩ part249)

private def part251 : Tree :=
  (Tree.node part243 ⟨5350145186, 40, 6977169⟩ part250)

private def part252 : Tree :=
  (Tree.node part236 ⟨231526656, 43, 15216⟩ part251)

private def part253 : Tree :=
  (Tree.node part221 ⟨17530969, 54, 4187⟩ part252)

private def part254 : Tree :=
  (Tree.node part190 ⟨1073296, 35, 1036⟩ part253)

private def part255 : Tree :=
  (Tree.node part127 ⟨37306, 29, 6748317⟩ part254)

private def table := part255

private theorem node_checked {p : Entry → Bool} {l r : Tree} {e : Entry}
    (left : l.every p = true) (middle : p e = true) (right : r.every p = true) :
    (Tree.node l e r).every p = true := by simp [Tree.every, left, middle, right]

private theorem part1_checked : part1.every (check 5 table) = true :=
  by rfl

private theorem part2_checked : part2.every (check 5 table) = true :=
  by rfl

private theorem part3_checked : part3.every (check 5 table) = true :=
  node_checked part1_checked (by rfl) part2_checked

private theorem part4_checked : part4.every (check 5 table) = true :=
  by rfl

private theorem part5_checked : part5.every (check 5 table) = true :=
  by rfl

private theorem part6_checked : part6.every (check 5 table) = true :=
  node_checked part4_checked (by rfl) part5_checked

private theorem part7_checked : part7.every (check 5 table) = true :=
  node_checked part3_checked (by rfl) part6_checked

private theorem part8_checked : part8.every (check 5 table) = true :=
  by rfl

private theorem part9_checked : part9.every (check 5 table) = true :=
  by rfl

private theorem part10_checked : part10.every (check 5 table) = true :=
  node_checked part8_checked (by rfl) part9_checked

private theorem part11_checked : part11.every (check 5 table) = true :=
  by rfl

private theorem part12_checked : part12.every (check 5 table) = true :=
  by rfl

private theorem part13_checked : part13.every (check 5 table) = true :=
  node_checked part11_checked (by rfl) part12_checked

private theorem part14_checked : part14.every (check 5 table) = true :=
  node_checked part10_checked (by rfl) part13_checked

private theorem part15_checked : part15.every (check 5 table) = true :=
  node_checked part7_checked (by rfl) part14_checked

private theorem part16_checked : part16.every (check 5 table) = true :=
  by rfl

private theorem part17_checked : part17.every (check 5 table) = true :=
  by rfl

private theorem part18_checked : part18.every (check 5 table) = true :=
  node_checked part16_checked (by rfl) part17_checked

private theorem part19_checked : part19.every (check 5 table) = true :=
  by rfl

private theorem part20_checked : part20.every (check 5 table) = true :=
  by rfl

private theorem part21_checked : part21.every (check 5 table) = true :=
  node_checked part19_checked (by rfl) part20_checked

private theorem part22_checked : part22.every (check 5 table) = true :=
  node_checked part18_checked (by rfl) part21_checked

private theorem part23_checked : part23.every (check 5 table) = true :=
  by rfl

private theorem part24_checked : part24.every (check 5 table) = true :=
  by rfl

private theorem part25_checked : part25.every (check 5 table) = true :=
  node_checked part23_checked (by rfl) part24_checked

private theorem part26_checked : part26.every (check 5 table) = true :=
  by rfl

private theorem part27_checked : part27.every (check 5 table) = true :=
  by rfl

private theorem part28_checked : part28.every (check 5 table) = true :=
  node_checked part26_checked (by rfl) part27_checked

private theorem part29_checked : part29.every (check 5 table) = true :=
  node_checked part25_checked (by rfl) part28_checked

private theorem part30_checked : part30.every (check 5 table) = true :=
  node_checked part22_checked (by rfl) part29_checked

private theorem part31_checked : part31.every (check 5 table) = true :=
  node_checked part15_checked (by rfl) part30_checked

private theorem part32_checked : part32.every (check 5 table) = true :=
  by rfl

private theorem part33_checked : part33.every (check 5 table) = true :=
  by rfl

private theorem part34_checked : part34.every (check 5 table) = true :=
  node_checked part32_checked (by rfl) part33_checked

private theorem part35_checked : part35.every (check 5 table) = true :=
  by rfl

private theorem part36_checked : part36.every (check 5 table) = true :=
  by rfl

private theorem part37_checked : part37.every (check 5 table) = true :=
  node_checked part35_checked (by rfl) part36_checked

private theorem part38_checked : part38.every (check 5 table) = true :=
  node_checked part34_checked (by rfl) part37_checked

private theorem part39_checked : part39.every (check 5 table) = true :=
  by rfl

private theorem part40_checked : part40.every (check 5 table) = true :=
  by rfl

private theorem part41_checked : part41.every (check 5 table) = true :=
  node_checked part39_checked (by rfl) part40_checked

private theorem part42_checked : part42.every (check 5 table) = true :=
  by rfl

private theorem part43_checked : part43.every (check 5 table) = true :=
  by rfl

private theorem part44_checked : part44.every (check 5 table) = true :=
  node_checked part42_checked (by rfl) part43_checked

private theorem part45_checked : part45.every (check 5 table) = true :=
  node_checked part41_checked (by rfl) part44_checked

private theorem part46_checked : part46.every (check 5 table) = true :=
  node_checked part38_checked (by rfl) part45_checked

private theorem part47_checked : part47.every (check 5 table) = true :=
  by rfl

private theorem part48_checked : part48.every (check 5 table) = true :=
  by rfl

private theorem part49_checked : part49.every (check 5 table) = true :=
  node_checked part47_checked (by rfl) part48_checked

private theorem part50_checked : part50.every (check 5 table) = true :=
  by rfl

private theorem part51_checked : part51.every (check 5 table) = true :=
  by rfl

private theorem part52_checked : part52.every (check 5 table) = true :=
  node_checked part50_checked (by rfl) part51_checked

private theorem part53_checked : part53.every (check 5 table) = true :=
  node_checked part49_checked (by rfl) part52_checked

private theorem part54_checked : part54.every (check 5 table) = true :=
  by rfl

private theorem part55_checked : part55.every (check 5 table) = true :=
  by rfl

private theorem part56_checked : part56.every (check 5 table) = true :=
  node_checked part54_checked (by rfl) part55_checked

private theorem part57_checked : part57.every (check 5 table) = true :=
  by rfl

private theorem part58_checked : part58.every (check 5 table) = true :=
  by rfl

private theorem part59_checked : part59.every (check 5 table) = true :=
  node_checked part57_checked (by rfl) part58_checked

private theorem part60_checked : part60.every (check 5 table) = true :=
  node_checked part56_checked (by rfl) part59_checked

private theorem part61_checked : part61.every (check 5 table) = true :=
  node_checked part53_checked (by rfl) part60_checked

private theorem part62_checked : part62.every (check 5 table) = true :=
  node_checked part46_checked (by rfl) part61_checked

private theorem part63_checked : part63.every (check 5 table) = true :=
  node_checked part31_checked (by rfl) part62_checked

private theorem part64_checked : part64.every (check 5 table) = true :=
  by rfl

private theorem part65_checked : part65.every (check 5 table) = true :=
  by rfl

private theorem part66_checked : part66.every (check 5 table) = true :=
  node_checked part64_checked (by rfl) part65_checked

private theorem part67_checked : part67.every (check 5 table) = true :=
  by rfl

private theorem part68_checked : part68.every (check 5 table) = true :=
  by rfl

private theorem part69_checked : part69.every (check 5 table) = true :=
  node_checked part67_checked (by rfl) part68_checked

private theorem part70_checked : part70.every (check 5 table) = true :=
  node_checked part66_checked (by rfl) part69_checked

private theorem part71_checked : part71.every (check 5 table) = true :=
  by rfl

private theorem part72_checked : part72.every (check 5 table) = true :=
  by rfl

private theorem part73_checked : part73.every (check 5 table) = true :=
  node_checked part71_checked (by rfl) part72_checked

private theorem part74_checked : part74.every (check 5 table) = true :=
  by rfl

private theorem part75_checked : part75.every (check 5 table) = true :=
  by rfl

private theorem part76_checked : part76.every (check 5 table) = true :=
  node_checked part74_checked (by rfl) part75_checked

private theorem part77_checked : part77.every (check 5 table) = true :=
  node_checked part73_checked (by rfl) part76_checked

private theorem part78_checked : part78.every (check 5 table) = true :=
  node_checked part70_checked (by rfl) part77_checked

private theorem part79_checked : part79.every (check 5 table) = true :=
  by rfl

private theorem part80_checked : part80.every (check 5 table) = true :=
  by rfl

private theorem part81_checked : part81.every (check 5 table) = true :=
  node_checked part79_checked (by rfl) part80_checked

private theorem part82_checked : part82.every (check 5 table) = true :=
  by rfl

private theorem part83_checked : part83.every (check 5 table) = true :=
  by rfl

private theorem part84_checked : part84.every (check 5 table) = true :=
  node_checked part82_checked (by rfl) part83_checked

private theorem part85_checked : part85.every (check 5 table) = true :=
  node_checked part81_checked (by rfl) part84_checked

private theorem part86_checked : part86.every (check 5 table) = true :=
  by rfl

private theorem part87_checked : part87.every (check 5 table) = true :=
  by rfl

private theorem part88_checked : part88.every (check 5 table) = true :=
  node_checked part86_checked (by rfl) part87_checked

private theorem part89_checked : part89.every (check 5 table) = true :=
  by rfl

private theorem part90_checked : part90.every (check 5 table) = true :=
  by rfl

private theorem part91_checked : part91.every (check 5 table) = true :=
  node_checked part89_checked (by rfl) part90_checked

private theorem part92_checked : part92.every (check 5 table) = true :=
  node_checked part88_checked (by rfl) part91_checked

private theorem part93_checked : part93.every (check 5 table) = true :=
  node_checked part85_checked (by rfl) part92_checked

private theorem part94_checked : part94.every (check 5 table) = true :=
  node_checked part78_checked (by rfl) part93_checked

private theorem part95_checked : part95.every (check 5 table) = true :=
  by rfl

private theorem part96_checked : part96.every (check 5 table) = true :=
  by rfl

private theorem part97_checked : part97.every (check 5 table) = true :=
  node_checked part95_checked (by rfl) part96_checked

private theorem part98_checked : part98.every (check 5 table) = true :=
  by rfl

private theorem part99_checked : part99.every (check 5 table) = true :=
  by rfl

private theorem part100_checked : part100.every (check 5 table) = true :=
  node_checked part98_checked (by rfl) part99_checked

private theorem part101_checked : part101.every (check 5 table) = true :=
  node_checked part97_checked (by rfl) part100_checked

private theorem part102_checked : part102.every (check 5 table) = true :=
  by rfl

private theorem part103_checked : part103.every (check 5 table) = true :=
  by rfl

private theorem part104_checked : part104.every (check 5 table) = true :=
  node_checked part102_checked (by rfl) part103_checked

private theorem part105_checked : part105.every (check 5 table) = true :=
  by rfl

private theorem part106_checked : part106.every (check 5 table) = true :=
  by rfl

private theorem part107_checked : part107.every (check 5 table) = true :=
  node_checked part105_checked (by rfl) part106_checked

private theorem part108_checked : part108.every (check 5 table) = true :=
  node_checked part104_checked (by rfl) part107_checked

private theorem part109_checked : part109.every (check 5 table) = true :=
  node_checked part101_checked (by rfl) part108_checked

private theorem part110_checked : part110.every (check 5 table) = true :=
  by rfl

private theorem part111_checked : part111.every (check 5 table) = true :=
  by rfl

private theorem part112_checked : part112.every (check 5 table) = true :=
  node_checked part110_checked (by rfl) part111_checked

private theorem part113_checked : part113.every (check 5 table) = true :=
  by rfl

private theorem part114_checked : part114.every (check 5 table) = true :=
  by rfl

private theorem part115_checked : part115.every (check 5 table) = true :=
  node_checked part113_checked (by rfl) part114_checked

private theorem part116_checked : part116.every (check 5 table) = true :=
  node_checked part112_checked (by rfl) part115_checked

private theorem part117_checked : part117.every (check 5 table) = true :=
  by rfl

private theorem part118_checked : part118.every (check 5 table) = true :=
  by rfl

private theorem part119_checked : part119.every (check 5 table) = true :=
  node_checked part117_checked (by rfl) part118_checked

private theorem part120_checked : part120.every (check 5 table) = true :=
  by rfl

private theorem part121_checked : part121.every (check 5 table) = true :=
  by rfl

private theorem part122_checked : part122.every (check 5 table) = true :=
  node_checked part120_checked (by rfl) part121_checked

private theorem part123_checked : part123.every (check 5 table) = true :=
  node_checked part119_checked (by rfl) part122_checked

private theorem part124_checked : part124.every (check 5 table) = true :=
  node_checked part116_checked (by rfl) part123_checked

private theorem part125_checked : part125.every (check 5 table) = true :=
  node_checked part109_checked (by rfl) part124_checked

private theorem part126_checked : part126.every (check 5 table) = true :=
  node_checked part94_checked (by rfl) part125_checked

private theorem part127_checked : part127.every (check 5 table) = true :=
  node_checked part63_checked (by rfl) part126_checked

private theorem part128_checked : part128.every (check 5 table) = true :=
  by rfl

private theorem part129_checked : part129.every (check 5 table) = true :=
  by rfl

private theorem part130_checked : part130.every (check 5 table) = true :=
  node_checked part128_checked (by rfl) part129_checked

private theorem part131_checked : part131.every (check 5 table) = true :=
  by rfl

private theorem part132_checked : part132.every (check 5 table) = true :=
  by rfl

private theorem part133_checked : part133.every (check 5 table) = true :=
  node_checked part131_checked (by rfl) part132_checked

private theorem part134_checked : part134.every (check 5 table) = true :=
  node_checked part130_checked (by rfl) part133_checked

private theorem part135_checked : part135.every (check 5 table) = true :=
  by rfl

private theorem part136_checked : part136.every (check 5 table) = true :=
  by rfl

private theorem part137_checked : part137.every (check 5 table) = true :=
  node_checked part135_checked (by rfl) part136_checked

private theorem part138_checked : part138.every (check 5 table) = true :=
  by rfl

private theorem part139_checked : part139.every (check 5 table) = true :=
  by rfl

private theorem part140_checked : part140.every (check 5 table) = true :=
  node_checked part138_checked (by rfl) part139_checked

private theorem part141_checked : part141.every (check 5 table) = true :=
  node_checked part137_checked (by rfl) part140_checked

private theorem part142_checked : part142.every (check 5 table) = true :=
  node_checked part134_checked (by rfl) part141_checked

private theorem part143_checked : part143.every (check 5 table) = true :=
  by rfl

private theorem part144_checked : part144.every (check 5 table) = true :=
  by rfl

private theorem part145_checked : part145.every (check 5 table) = true :=
  node_checked part143_checked (by rfl) part144_checked

private theorem part146_checked : part146.every (check 5 table) = true :=
  by rfl

private theorem part147_checked : part147.every (check 5 table) = true :=
  by rfl

private theorem part148_checked : part148.every (check 5 table) = true :=
  node_checked part146_checked (by rfl) part147_checked

private theorem part149_checked : part149.every (check 5 table) = true :=
  node_checked part145_checked (by rfl) part148_checked

private theorem part150_checked : part150.every (check 5 table) = true :=
  by rfl

private theorem part151_checked : part151.every (check 5 table) = true :=
  by rfl

private theorem part152_checked : part152.every (check 5 table) = true :=
  node_checked part150_checked (by rfl) part151_checked

private theorem part153_checked : part153.every (check 5 table) = true :=
  by rfl

private theorem part154_checked : part154.every (check 5 table) = true :=
  by rfl

private theorem part155_checked : part155.every (check 5 table) = true :=
  node_checked part153_checked (by rfl) part154_checked

private theorem part156_checked : part156.every (check 5 table) = true :=
  node_checked part152_checked (by rfl) part155_checked

private theorem part157_checked : part157.every (check 5 table) = true :=
  node_checked part149_checked (by rfl) part156_checked

private theorem part158_checked : part158.every (check 5 table) = true :=
  node_checked part142_checked (by rfl) part157_checked

private theorem part159_checked : part159.every (check 5 table) = true :=
  by rfl

private theorem part160_checked : part160.every (check 5 table) = true :=
  by rfl

private theorem part161_checked : part161.every (check 5 table) = true :=
  node_checked part159_checked (by rfl) part160_checked

private theorem part162_checked : part162.every (check 5 table) = true :=
  by rfl

private theorem part163_checked : part163.every (check 5 table) = true :=
  by rfl

private theorem part164_checked : part164.every (check 5 table) = true :=
  node_checked part162_checked (by rfl) part163_checked

private theorem part165_checked : part165.every (check 5 table) = true :=
  node_checked part161_checked (by rfl) part164_checked

private theorem part166_checked : part166.every (check 5 table) = true :=
  by rfl

private theorem part167_checked : part167.every (check 5 table) = true :=
  by rfl

private theorem part168_checked : part168.every (check 5 table) = true :=
  node_checked part166_checked (by rfl) part167_checked

private theorem part169_checked : part169.every (check 5 table) = true :=
  by rfl

private theorem part170_checked : part170.every (check 5 table) = true :=
  by rfl

private theorem part171_checked : part171.every (check 5 table) = true :=
  node_checked part169_checked (by rfl) part170_checked

private theorem part172_checked : part172.every (check 5 table) = true :=
  node_checked part168_checked (by rfl) part171_checked

private theorem part173_checked : part173.every (check 5 table) = true :=
  node_checked part165_checked (by rfl) part172_checked

private theorem part174_checked : part174.every (check 5 table) = true :=
  by rfl

private theorem part175_checked : part175.every (check 5 table) = true :=
  by rfl

private theorem part176_checked : part176.every (check 5 table) = true :=
  node_checked part174_checked (by rfl) part175_checked

private theorem part177_checked : part177.every (check 5 table) = true :=
  by rfl

private theorem part178_checked : part178.every (check 5 table) = true :=
  by rfl

private theorem part179_checked : part179.every (check 5 table) = true :=
  node_checked part177_checked (by rfl) part178_checked

private theorem part180_checked : part180.every (check 5 table) = true :=
  node_checked part176_checked (by rfl) part179_checked

private theorem part181_checked : part181.every (check 5 table) = true :=
  by rfl

private theorem part182_checked : part182.every (check 5 table) = true :=
  by rfl

private theorem part183_checked : part183.every (check 5 table) = true :=
  node_checked part181_checked (by rfl) part182_checked

private theorem part184_checked : part184.every (check 5 table) = true :=
  by rfl

private theorem part185_checked : part185.every (check 5 table) = true :=
  by rfl

private theorem part186_checked : part186.every (check 5 table) = true :=
  node_checked part184_checked (by rfl) part185_checked

private theorem part187_checked : part187.every (check 5 table) = true :=
  node_checked part183_checked (by rfl) part186_checked

private theorem part188_checked : part188.every (check 5 table) = true :=
  node_checked part180_checked (by rfl) part187_checked

private theorem part189_checked : part189.every (check 5 table) = true :=
  node_checked part173_checked (by rfl) part188_checked

private theorem part190_checked : part190.every (check 5 table) = true :=
  node_checked part158_checked (by rfl) part189_checked

private theorem part191_checked : part191.every (check 5 table) = true :=
  by rfl

private theorem part192_checked : part192.every (check 5 table) = true :=
  by rfl

private theorem part193_checked : part193.every (check 5 table) = true :=
  node_checked part191_checked (by rfl) part192_checked

private theorem part194_checked : part194.every (check 5 table) = true :=
  by rfl

private theorem part195_checked : part195.every (check 5 table) = true :=
  by rfl

private theorem part196_checked : part196.every (check 5 table) = true :=
  node_checked part194_checked (by rfl) part195_checked

private theorem part197_checked : part197.every (check 5 table) = true :=
  node_checked part193_checked (by rfl) part196_checked

private theorem part198_checked : part198.every (check 5 table) = true :=
  by rfl

private theorem part199_checked : part199.every (check 5 table) = true :=
  by rfl

private theorem part200_checked : part200.every (check 5 table) = true :=
  node_checked part198_checked (by rfl) part199_checked

private theorem part201_checked : part201.every (check 5 table) = true :=
  by rfl

private theorem part202_checked : part202.every (check 5 table) = true :=
  by rfl

private theorem part203_checked : part203.every (check 5 table) = true :=
  node_checked part201_checked (by rfl) part202_checked

private theorem part204_checked : part204.every (check 5 table) = true :=
  node_checked part200_checked (by rfl) part203_checked

private theorem part205_checked : part205.every (check 5 table) = true :=
  node_checked part197_checked (by rfl) part204_checked

private theorem part206_checked : part206.every (check 5 table) = true :=
  by rfl

private theorem part207_checked : part207.every (check 5 table) = true :=
  by rfl

private theorem part208_checked : part208.every (check 5 table) = true :=
  node_checked part206_checked (by rfl) part207_checked

private theorem part209_checked : part209.every (check 5 table) = true :=
  by rfl

private theorem part210_checked : part210.every (check 5 table) = true :=
  by rfl

private theorem part211_checked : part211.every (check 5 table) = true :=
  node_checked part209_checked (by rfl) part210_checked

private theorem part212_checked : part212.every (check 5 table) = true :=
  node_checked part208_checked (by rfl) part211_checked

private theorem part213_checked : part213.every (check 5 table) = true :=
  by rfl

private theorem part214_checked : part214.every (check 5 table) = true :=
  by rfl

private theorem part215_checked : part215.every (check 5 table) = true :=
  node_checked part213_checked (by rfl) part214_checked

private theorem part216_checked : part216.every (check 5 table) = true :=
  by rfl

private theorem part217_checked : part217.every (check 5 table) = true :=
  by rfl

private theorem part218_checked : part218.every (check 5 table) = true :=
  node_checked part216_checked (by rfl) part217_checked

private theorem part219_checked : part219.every (check 5 table) = true :=
  node_checked part215_checked (by rfl) part218_checked

private theorem part220_checked : part220.every (check 5 table) = true :=
  node_checked part212_checked (by rfl) part219_checked

private theorem part221_checked : part221.every (check 5 table) = true :=
  node_checked part205_checked (by rfl) part220_checked

private theorem part222_checked : part222.every (check 5 table) = true :=
  by rfl

private theorem part223_checked : part223.every (check 5 table) = true :=
  by rfl

private theorem part224_checked : part224.every (check 5 table) = true :=
  node_checked part222_checked (by rfl) part223_checked

private theorem part225_checked : part225.every (check 5 table) = true :=
  by rfl

private theorem part226_checked : part226.every (check 5 table) = true :=
  by rfl

private theorem part227_checked : part227.every (check 5 table) = true :=
  node_checked part225_checked (by rfl) part226_checked

private theorem part228_checked : part228.every (check 5 table) = true :=
  node_checked part224_checked (by rfl) part227_checked

private theorem part229_checked : part229.every (check 5 table) = true :=
  by rfl

private theorem part230_checked : part230.every (check 5 table) = true :=
  by rfl

private theorem part231_checked : part231.every (check 5 table) = true :=
  node_checked part229_checked (by rfl) part230_checked

private theorem part232_checked : part232.every (check 5 table) = true :=
  by rfl

private theorem part233_checked : part233.every (check 5 table) = true :=
  by rfl

private theorem part234_checked : part234.every (check 5 table) = true :=
  node_checked part232_checked (by rfl) part233_checked

private theorem part235_checked : part235.every (check 5 table) = true :=
  node_checked part231_checked (by rfl) part234_checked

private theorem part236_checked : part236.every (check 5 table) = true :=
  node_checked part228_checked (by rfl) part235_checked

private theorem part237_checked : part237.every (check 5 table) = true :=
  by rfl

private theorem part238_checked : part238.every (check 5 table) = true :=
  by rfl

private theorem part239_checked : part239.every (check 5 table) = true :=
  node_checked part237_checked (by rfl) part238_checked

private theorem part240_checked : part240.every (check 5 table) = true :=
  by rfl

private theorem part241_checked : part241.every (check 5 table) = true :=
  by rfl

private theorem part242_checked : part242.every (check 5 table) = true :=
  node_checked part240_checked (by rfl) part241_checked

private theorem part243_checked : part243.every (check 5 table) = true :=
  node_checked part239_checked (by rfl) part242_checked

private theorem part244_checked : part244.every (check 5 table) = true :=
  by rfl

private theorem part245_checked : part245.every (check 5 table) = true :=
  by rfl

private theorem part246_checked : part246.every (check 5 table) = true :=
  node_checked part244_checked (by rfl) part245_checked

private theorem part247_checked : part247.every (check 5 table) = true :=
  by rfl

private theorem part248_checked : part248.every (check 5 table) = true :=
  by rfl

private theorem part249_checked : part249.every (check 5 table) = true :=
  node_checked part247_checked (by rfl) part248_checked

private theorem part250_checked : part250.every (check 5 table) = true :=
  node_checked part246_checked (by rfl) part249_checked

private theorem part251_checked : part251.every (check 5 table) = true :=
  node_checked part243_checked (by rfl) part250_checked

private theorem part252_checked : part252.every (check 5 table) = true :=
  node_checked part236_checked (by rfl) part251_checked

private theorem part253_checked : part253.every (check 5 table) = true :=
  node_checked part221_checked (by rfl) part252_checked

private theorem part254_checked : part254.every (check 5 table) = true :=
  node_checked part190_checked (by rfl) part253_checked

private theorem part255_checked : part255.every (check 5 table) = true :=
  node_checked part127_checked (by rfl) part254_checked

/-- All outgoing edges stay inside, and every parent path leads back to 2. -/
private theorem checked : table.every (check 5 table) = true := part255_checked

def values : List Nat := table.entries.map Entry.key

theorem reachable (x : Nat) : Reaches 5 x ↔ x ∈ values :=
  reaches_iff (t := table) (by rfl) checked x

theorem distinct : values.Nodup := nodup_of_ascending _ (by rfl)

theorem count : values.length = 3050 := by rfl

end ZeroSplit.BaseFive
