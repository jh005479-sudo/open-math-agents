import A057905Compare

namespace A057905Ternary

def valN (x : ℕ) : ℕ := x*(x*(3*x+6)+4)

theorem cast_valN (x : ℕ) : (valN x : ℤ) = F x := by
  unfold valN F
  push_cast
  ring

/-- Packed candidate inverse values, 64 entries of 13 bits per word. -/
def invWord (q : ℕ) : ℕ :=
  if q < 51 then
    if q < 25 then
      if q < 12 then
        if q < 6 then
          if q < 3 then
            if q < 1 then
              0xc40b256bb2eb8355185b0e4002420d5a51807788073b6f320a478b06246e206d149d36620ce1604b34e39c9a3d536405f8eacb4e534d73cd1831677d22953cb6e9c9885a6bc23fb84694f58d08ce4879b3800299c5ed8dc007f211bed4428ece631550922de02000
            else
              if q < 2 then
                0xb7e651df5aa7e0c94e44afa8c4883550dd2f82f5a68f6ee0771120bb23e52e8a647b0a784b13d0b4e32d2512ef83ba55114256aa4fc10791f49535332c053ae8086c7cc725b328a547138669a050b1082a2b36f8b7e1d8eb0146b7928046d32d1759ea829656d09f
              else
                0x94921dc4a4947a7c1da1cdf22e1c39dd9ac69ab23fad59548d2241da160d9715cae186763aea1429817801a5091a3133e4142eda2dc40e963a696593d9d51dc18b12fdcc693f7f2001c0baf2a9a222d981d67b25f95f1ae8c0b7c278aa44406351e4bd548823464d
          else
            if q < 4 then
              0x3db110f0a46e49820814d330e594422eed28a4235283c8f26ac856c9abee14014a702c954ce3a3595df244dd9026d313aa8c95c27eb1f088e65c5751b021b448c14b14a2c11a41985a463a9b75670eee225784f2db5da669044e7e14c6565feb51c030245d430c00
            else
              if q < 5 then
                0x120b775d4534b6ae4d0c9cf8c60a91a2f0c0b1e5f01615b10004223c0a24db68c9058e084da9b35a216770b2c46430a7227a44143e2341864e0446db9e017ec98e53d1eeca95686a665b027d3895bfc567d330db163c2439b813fbb022f397c4d5b64d60fe098c58
              else
                0x11e15d09a980e981d6e94083fd556cbe0fb18d5c2b48f4c970a072543086dd1d436f25ba10953cc913c666166e04e388c49eedd87a5a7a4cd51881d6a54959caf151cb866c6edde61ccdda0ea7140dd969e34caca5ea0c785f258f8520bd80440510a18131fb0578
        else
          if q < 9 then
            if q < 7 then
              0x25e1a62be263c3735de8cbb0e8c743e4252b66f50d2be87708f751d6312d317ed27206872fe8a482815c9e44033b505248ce58d464e8b1c5215a3ca23aba46f88d47cbe8e73c19495353a002f7742580e3e36cf9313f18ad98047c5545ef912d2d682395393a60cc
            else
              if q < 8 then
                0x8be881e51807690ab9b0e1f2877274199b9c029c579742c993936c4cfdcba35c906114f8daaefc2c1b5283cab5f02bd15e60d52490ec086394b5a3b782e8f4cec5b8e1838056168b5ace8ade4df190e32f48e08e37b32956caefbd6cb8da9f50d43854220b2f8f8e
              else
                0x5debe8249cc778f33afa9ff50437b08d883056777b3a617ee70a746500686c8b372aab425c567a1c31c85854e7b1e84ddc00a523a5329cf0c89125533c4299a836c4e99ec460f1355ca2de1a52574e101b4b3445e267c47d15c91660a92a52ed20387ecce4546a8b
          else
            if q < 10 then
              0xb1c0dc53ee24f6fd5bfebb00fe70bdbb0c82d9f7fe2eea3962ee83b391057caf73e480f05ab42fb77c2f9afccf08c9c858ca2cec24513e03acbc512001d25ca89a82f587809770048cd7c15b8a3638bb4aeb528e81ac95ea97d72a8d507206a632b2974f101d184b
            else
              if q < 11 then
                0x212582d6900822a65c55f82dc22d5afa5e4e0ce9ad4fb202c8a722b63be576d028ed8c4ca3e272492a0d06c589a7ce2cb45dec273e544ef2b91e71f2dbd4ccb2ee7b199f4e9048c89e1f792d8383cb7bb4f0584edb5385855c80a2143d9c94ee9955150b2ab30cf7
              else
                0xb338042f889a16710691c4f5cd80ea595cf49485bf552626e269666c0bcda8250c963d0686435d4d3ad947d4eb476a50ba9d499d5ac290232a4ef3b203127de2d8795be1c8685bc99f2a156c586f626acedfd51240bdd4db02f50d406dea2edcc81bb793495af679
      else
        if q < 18 then
          if q < 15 then
            if q < 13 then
              0x38155881761c2c0ed5da1f0cd17c10d218595ca2a7b2c26d87ddafa92719b0d67822b66c6527e4a4be1d029ca11c89a73420b52963f8f9289c598a4a563c4c52cf7b71e7120c9838bd4b005b73a57dbae665b8a5c8da2d4c92b43952a457935549e3f34d019883b4
            else
              if q < 14 then
                0x8a253066d46253a38de813a006989da041c8e0041c0cf08c8dc38bfdde136b3f2983a5607e07348b5962ea70481084237930a9635f52e55ed8c53372d42524c8bf9caca1abc5581b3543846253df38323942cf6b1be500ed1a98067b411685e8bcf701591ed5285f
              else
                0x80b74a6a107f8273acb1361991081d322528f1770e41861ec3b22751f0de42775ee5ed0e555cc0e0dc992f7994a7f09c22aedfc9d3cb38dbf44f5f855f0c9d56b9edd9058406bb0db45207e3776527e31c7f2758b5d13c9ff739f153269063f01123b0e688c4809
          else
            if q < 16 then
              0xcc60646f542af6509657006a9dc355c5863b91b0e73b3e9e44c854a42ba1a97a5441b8dc39a9bb7f6b1c722a6c65f3e491c938ddb9918c20697fe946cc96f7820438e28542655dd6b4839e77c44b184e5b6b4c0f31e5cbdca2cdb2909c5605da6a32b9b501e0e579
            else
              if q < 17 then
                0x6e356537352bb101f4327899966147397ac686a5b1471b9559d433e443284687b2788e02c4494885afd1b47738b86974a1e6af22e7ae1a88041c5d828990a2da5415c5eca1c7aab0e412e62842b8f7cab9bef744cba41856d183698090c21b54e477359719196a8
              else
                0x425839684597932a8300419801b5b15a4ecd3928c38fea5b6bd20b337b08da46979b0bc126f89f3340de53c25578c79c38eab60c9062dbc932a95413d4de97651586c630c28c4c68043375ec24fbae8ccf264618e20002666f200d588191c72e12c623891df1425a
        else
          if q < 21 then
            if q < 19 then
              0x3cc12fad87446b981325ee54f60f23061c672d3a54a9fc11116a473ae3eaaf98e2b2c5021943df3859d2688e9b4697206941707076727da03826b1680ad02a38ab4b89ed01149bf49e82ae782aab4ef55b90644686e9bc7068ad13543c39824b048ac80ade810a9e
            else
              if q < 20 then
                0x94299e22a8f346e28b7a10eef46a6289c6c0d7f069bc6d61ea6006494241ac5075c80a5594ac9b5e8e624e6f0335b6ae1e8f46633c153698a33d627e5a49ac8340afb55957b4c638a2c9cd9ab127114a070604a7200f6494aac7d7b6844d602e39b851048e3ab0e7
              else
                0x9cbe388e7d46c1ec827df8afeec7392bee5362f1a692a05d13373f0d0e807147d81f36d6b341658021db066c63286f3c300c436dadb98b1d1f91db4eb132532e960b1b271ea03a94865f60d8e144287bdf32ad1cf02d99153c604f727dc3e82e8a36d4929619065f
          else
            if q < 23 then
              if q < 22 then
                0x14118ed4ba9ea703394cceaaa317f4eaa980f498a1a4f89629b14ab4ab30f74159a10ee8cb8b3249085920a30f521d592292256041a93158dd58eb5ce1c70b7086325556ec7d0d346140987af97b89d246b206a4a7498e3adbb34f003dab5ba132da1596b8be513d
              else
                0xb64df6631a09773e5f0ea025a668c8d631bca3d61438f4b620ee4ea9c36240d8c6af5b1a57af26b4fa8e27facdf7c2053cda025b07024c4d9e0a781b14972a4f8882cb8857cd93b0268611020884ba6a5d474e51d71d4bbe81784511391f8ea14b473be438a97489
            else
              if q < 24 then
                0xd632c88be24ba98d3d30057e3be9dc9e1f8ee2c343719a3b2479800d518b833d68716d0ad0a05739127c95548db5be212e255b85d6320ccc2234b0ce0a2f479405ba48498f5846ac9c400f20a6b61f00f472ce573862e14a8583153ea6b5b6937a90d17d6e98c80
              else
                0xcbd6045fcb4f75dbd3a4762ec3b7ca6e9e592497abaffe846de3aaf9e95f9f9431525c06d7126a19991010e921818a50e24a92417df5b8dd5196684ae60a786150c1db07eb6215539cad19f54145b9bbc14f1b93e7c494bc4578ce8001c9a0802083f4980a690ee5
    else
      if q < 38 then
        if q < 31 then
          if q < 28 then
            if q < 26 then
              0x4748f245986c1b2fd0c32c0df5ad3c90dd3aec939f827308859e847bbe643f5a5a10bd56388d285455fa146287dc70cb50ac569563eba0d4be74f77f61455c4307787d90e312195329b0067eb5ec422534e1b339cb959cf724ebcd0585465c815e0a5e5f7d41a32e
            else
              if q < 27 then
                0x7a52b60228ec0573a25c42a8f503f4c35382cdbaff25febe69f5abcd48716d8cda6b5a5df5f6f81529da69c46a425d64161163d65d3171a40f96280c832b2d03dac9b367a6b0211480074d9fb5ff5128bb067f1ba564dbf9e28fb2765272dbb662a0764a3a03449a
              else
                0x32141f11f715b4558ad8a808a8b753a38deb71423a2cab212279a2a41c83f18f51073588e083b267e434120f3c299d5b325095da7ca2ca2f7a0a98553d950d73da23525b6d3cf7a87cc945aeca2d8b217d95bd5bd8d41ad716ed6d138ac881bb3e7442929aa3ea3b
          else
            if q < 29 then
              0x76e90bd0603520ae28b8f9ec5a7243ff49c6b0037d3c24fdc29b988907e054a567db04931d58aa27fb5c48cef64a4459496e255e4903beea36f206d5a760a66c403d3b248ddd06e554abfc7cef9b1c898912be679c85c28cec02b51242c141ab9286ce5544eda2ce
            else
              if q < 30 then
                0x51118288050079bf11666920912224bd5b9f6bf2c6b2d65f2c4a98c51e59314a1a4d5a6ac1e42cc23ce5b0af0ac06fdcd1fd95eb59a0ff8416fde2c8172c9d8b24624b9c05631b9a5793953891044214b29bc14607af34a5d56cca41d1d19f9a9842e4d26e5da941
              else
                0x9eba8403ec5bb73018f4162a5b34e9a7ed5f06087040f5d49044c1f5cf8d6341e21b1c8e800d8d135176ebad40d12ec2e844a00817c2994ce8265a8952b85541e63cba219d28068816a702f9ed48333443092cef76ac2fb1770bc0b79be9458d0c95c74e8de86159
        else
          if q < 34 then
            if q < 32 then
              0x9685c952162a14ad0cedda3005482814a6d7976bd8339e2decc737548a5e1a35a08848aea667e809fce92950bbf049b2f176689d02397685e3082804ac5927044806350b41ee8132db8929285025ac5dd3e0b0c374b4b7a2b894b83f130eb1ece696fc9bcdee9735
            else
              if q < 33 then
                0x21e8851686713405bb7d073399c5a3d1cea31070d4a8795a892338f423275942653a1ac167cb885f9ab1893116c77944aec50b6b87dc2a49e0e79443c5597176705528632e8af3da474a783633353c423b20fa6268065b5ec213457440c44c80a8c8471d76aa92dd
              else
                0x2435b5b0869d221448d2c943b9a4a84747001f9c8a0a28296aa787d5d2a71232667409796ba9101e19a02102888ae4173a5265007f1067af1a03a9ae2090c9967148a57048710df00b030daf8e626fc5e64218b9160bc0547fec2f237cb26ddc505bd4a4d6d2c36f
          else
            if q < 36 then
              if q < 35 then
                0x801e266ecc87a9690128ef65fa7ae4716c478f24f5c7c44f16d86303d4d412fe19eccbd0972f175d0de162612702e9a06d3e84cb6436461b914f38acc669eb288c913d1997f68ca07d9b1332aff275e4cb1a2d78c445a2298a44234f30b8cfb5037444b42e3fe862
              else
                0x38ccf618cc5ed2fdb28aa34181898c605652ae315d161aa7e173bc1bffc85d29d2ca4a0d9531858ef4bc6719262849d86840c1c30ba4c65ad823746d942d266485c0b6138a486f47a104e934d22102f8afd2601a0c951daea404c3ba1bcd5d4275c446c3308a714b
            else
              if q < 37 then
                0x91b342a7c332fad6c31a1c6f5602312b54500c194fb6edcd695dc8e0d32b0892cbb2b90f18b3a8790cec8abf17950b2ba8c3638936e223b17267f916b399d253c80a486a1e8ae903565e823388bc20448148189a576c1799063838984a8744f6e088a7e64485b722
              else
                0x966bcc12fb01e9a9cd91e745f444f8f2a7612f26174ed8d66af93f658c5aea34e256618609acfe7285cba92762d8a647b42ea91865264fc0f03c5228a9a0ee744dbdc169644b0adb84ac8d08788020323ae3452a3a4585f2204add8e90f89fe76fa08c304a0035ee
      else
        if q < 44 then
          if q < 41 then
            if q < 39 then
              0x9d4d1adc21613447b34b1661572bb03d581aaf891f4f3dc50743a68c3b24a62bc64fc13eb22bb2467d90a01748190ccc1608cdd52b80ed8b542d33bf9b88913223b1e540e33364b17293ba8b346daf35494e538d7a71c10599c73c7b787b9520f24cb805ca28c57e
            else
              if q < 40 then
                0x3df9d0024eed6c95db5729abf905f3da63f390f2132032f481f57b5c949578d82b31df5a4e8ef503930e23bb3599be4b12d48521b34d3104c19007cfa919c640909aad17d752b8470d64bd7028ad46e27391af863701ab32cd172d11ad79c45ad723d82775e2c74a
              else
                0x2acca9670ac438c14b14f5c58236bb5bd458869897e36dbfb7ad45f16286f8efd3df54a16a4b1b246a0bae721213bbc61305c28850f86407a48a232f34ed8340a0c0f2c25d6d54b683ccccd511210e06349bb325e4abab1dbfed5f37c07b494928f6444ce03c5063
          else
            if q < 42 then
              0x45a1e65cb653613ed8505c2e5c259a535b92f60bc3b83abaaa709f523886821f0207041f1580b49f2bfe928b031ba81819d328b64f9967c5185dcb3e041aa90cfb8b75fc65c0541c2458897eb833ae764ce21a866c0cb51de464db763bdc4cc8ee8cb99f4b03617f
            else
              if q < 43 then
                0x6f95e06e474827cadc5c5d632089f5b826b61cc2b23045f594b5b83316c4c28906d70e425fc74e8ceccc6f363b78609e1de0cabbbcf4d1228595d0a0c9351f0e25674b5680131398d0d281a69201076e620446b2e98b019d52417648083fedeef9a0b8db671e3659
              else
                0xb15621e88a0b55bce406d9eb499c1415118eb6018c9767293609abd81f4200edcabbb455b06a61a282b2d1fe1cf892e3a4a108d62f546909b5367960be8ab6c4938b9af91c0a3a830a02514a6bde5db36e455c97339ad123056138a810342e923e91f73e05582ca3
        else
          if q < 47 then
            if q < 45 then
              0x4ac89105ad8a18993384fb21a5ac6831573cdaa57ec6c217ebed3c2609e770b7aa59415404a846068b1c0bbeef00ec5fb9e10fd368b809a0d31f76072166ebc7166bc16453d936f496ac48ab93029104ad56aa482ac114897f928256d5a14bd24c24c4da88bacecc
            else
              if q < 46 then
                0x8e9d02486602157a5563174f5f56da05af9831c5f448ca7e0c75b9fdd7c6303d49144f8e59607f6bd3fbd29e2d95b1dedb024cbf72388a26213ed3acd36278d87500728188407011fbc260d24658a861965abb3622b1b2bc9eb3d3486b75cbff84cb26b8da8e97b2
              else
                0x25a376aa76256834137da4f563af96342c4cbb48378e04ebc9d994e1ff64b0990209d4298de3387118df88f2aed0dcdfe604f1919070190354b66147e10a8481c6973827a7bcd20191cb7c0912351c441c445554f61f95451366ae91655b545f6b225be2a23e1705
          else
            if q < 49 then
              if q < 48 then
                0xb45c30d78ecefb2701a4cc524016e07c63c6c7b7df8155c2c422686264e2d32108f751d68417f7a6f3dc07e71b18a509fc2e04cc23595532d8b9d164be462e09f22cd9ad118d15f3785fcd9cab7fa2d5a34a625938753e348989465269c1c8c1983aae60357a74b7
              else
                0x8be5db0fe0b9aa6333646ccf7d581519cd3cfb525b2930c2120643f0fa15f6041b438a44370f6a19cd1ec8cced922a8b14a574ab7a32904064c7c3304b68f62c847f19691afb886144acc645ebaac4e340584aced84a00b87562547583f4980a92844887f4ad696f
            else
              if q < 50 then
                0x402a966eb43dc6a9cc7f27395f347c43ad84a5892361e29f87ff7a8d1c901d6d43e39871d778bf37405dc41e6a6547be9e5409bd263d7d12e42a866b2e510ae4904bf31583c2da1b1e83f4084b7879737fab977927022632cba23ac856366e7a7855122a6dfae013
              else
                0x7888e81b4f655243c3c8ff482c78914e55869ed68fe65a8ff62e31117ddcbb97e9beb96a82232a653d0ee5630dcb1842d80cad9981a941b1ac1fe65b0364331682317217b1d93f339007ad9779651e75dc4a8d5172c921d943869459d54b1c406ed9941d50c00ba8
  else
    if q < 77 then
      if q < 64 then
        if q < 57 then
          if q < 54 then
            if q < 52 then
              0x13e01c590a1c5a2ea7c6ceecf867a5f056f71c23c4bbcd80926c6f101e5f32fe027b03da7f4d2499042c88423a56d0658cf5a9d16a8e24ead17ec6c312ec44c20d50cb22d24826344c4e6dda4c224dbd3495a5815572a59ebc924420a942a0b68269125534171461
            else
              if q < 53 then
                0xde8e4e61491302a45ca83444143c37c00559556353e59fa833191fd6e614b296c7ddd665038a757b2d6d67e9dc3cac7f207e915925472126c2ab99b49a48b10bd679d97af4ebd0acf4c4b2e29b0c6991e96842f2994c3592e030c431bb81296a973759681be8ff1
              else
                0xb05257af4d39a975a551b289616c9506d641530a9351710e6fc2c5f4fe282436477740347894dc160361caf95ef5e5938089f465a7700bc2bb560008aad214eb8d97ea2a501ede183116e803f8a261364b535c0bfcb9408da925ad1981869aa97fd1f029be9476be
          else
            if q < 55 then
              0x28caf61a66b73110c1b06488c31b3e326c804844f8623dfeebc175ee5a6f2e8ed5fc1285d6f71a403961e9ae183b90a7baa4f7db61a465cd84f524e7b66b00e84005ca399da126e46d5b68bf230189758d1a6195377505bde0603ebdfd9416d3912bbfd75e564beb
            else
              if q < 56 then
                0xbea00b6392d3c91e478432c76517f88b188aee79dec6b13df8dccc03314a6437b6f5c301aa14f923c168ceb6745c88bb5488a528caf4537162c62432809234a7ed96adc798325c711ca248b2f65b10b8c55c72e7d0138a04f98fc91ab3191255850c3c9f45a74613
              else
                0x96452ced90e3c4bcc981f3000ab0bd7a4b601a7bd896265862e7ab5603d3b4f5b57325ae378f5a4996305b6083cc09e392d59471412a36141f09b88798de400c326d45b143b22f5397aac9a12fdb1cf5c08ff0dd61b9ac35d8d2e893ada46dbcf009972e245283aa
        else
          if q < 60 then
            if q < 58 then
              0xbb69d4aca35a809887a97bf4e75e45665c7edf39485bf5a54d351bb9684edc5fc25150dea1ceec55f940ce2468d4154ffc1f950539811f731701b97b5325190c21b713e5e820dcd38dcc2247163f1320411d00636a8596ccd860774915c1cd5a3eb718d6917c67c8
            else
              if q < 59 then
                0x99df8a91430db37112606185a416acbcbd65a20aa2ef99970ff0812e7c64413e095e124b9b73342864810d82ad4ed9c9695449b4f03f127a38354e81886f210184146051b74ab63dc622df638cb549c1d1d1a232bb828dea7acea56b106c7bc6ec3669af4c23987
              else
                0xbaa3f2924e72e714e46af081092478c2efc00aead9cc54da52bc8841f2c37cded2bfd422e1d2ea7ed5e24e7736d5c95e68a5a0735103b7a9182df26b433c77b9641431855f90811a2c24ec8076cb2650e98d932985dca190df78701f0d1087a6c3cba7178e48b7b7
          else
            if q < 62 then
              if q < 61 then
                0xab313a24144dd940118c8167a03db8f00b0383a2f12cc1fe83cc797b514fdf916630d0c5ca20f142662912aa852632a082c5224254e462d4bd588274cac16eebca0524d50bd179fc1edd564ad66675aa5dc2f18a5692c5d18a8b577a6152463484ab40124425b728
              else
                0x2ff33fe76a7f35820cfb1faa833efaa66bdaf8f61ed61f2b71921560890b6c16e262607e7666a749a64d6fe10f616233d63f0588c02e61027760195c0139d033692538249e807a1afc2bf275a968168c441a624099635f566c699fba5cdca244aa08c024243ef24c
            else
              if q < 63 then
                0x9c5be16f2907959307ed9558b5970e10535e7d43ca362abf8cf2bf78dc8a793fc6f4c6aef0c405bd5d8da4c6dbea65c0caa3af79c7cccd2714c72c133071d5f1ea7821fd725cfeb5a02b4e720960409589c876ff85acbb3720f186022c4d9682dcb8999752e32f80
              else
                0x2d4b862a801e3a6a88086c75231c58e10b084f965b9cc4500741c9ba5a8c3d87726acefd912a96c34b86dcacd779d7d352df6b3c0518e65ae124fcc7c33436966b1a55fa6b69736aaac315fa3858907b95070a1d78e65da19750bb5eea79e57305aa72db4f110d6e
      else
        if q < 70 then
          if q < 67 then
            if q < 65 then
              0xc75e5af19172fc679ca0c50f3c1843305f5c2eab0c2bd5ccc4c017baba328aab0449ae0e5e0eff5780ff0730b35538c08a22371f479e2e24966b9ae9bbc732ed21bc1578e8ef443a259777060b51caa506451b7ce4f24ab5d2ac8dc4909a19c823348e333c3bf65a
            else
              if q < 66 then
                0x4301a6aae4059aa93dd42277985f2a66c22a41d839a72851c392a25247aa8f43e8942349ccab7cc86e2527431c3669a54462e98284f39095ab1cdc5811d4c738e3a6147d2ce64ae1d141b698a7e0b7a5a11efd7ff30f8b06536a817235badd9093c9733ca1e54599
              else
                0xcc928d255335f8d73ea722e2961884bfde773c9a09d1fa6a2d2302b5df402a5129fb661b268d7bb8244480814162ad4cc142e62fbe40de0310a3c10fc04e2ef908758e25cb824fa117dc4d738ecb98be465fd043e0e386e8c1f196596479578d75cc4846411ba255
          else
            if q < 68 then
              0x5421ff962a9d69996614c682735d8d5cd5d33e88cdb139e1790c88992c9cb217d6c5e1b5452677462891a15eed72adc67c956cc3cb5228529d607b76da0cd06997a0e528b140c8aa5d33e83665d86c81a4e3805805fd332153f3ce7cf425aed50c41419e7afa4fdc
            else
              if q < 69 then
                0x3ee49d81b6b032e153aefbd294c360b0c3bcd44bd150b0cde01a0ad397a14d27f6ab54450056531ee810c1097e488b84446a14868aaa619e9e87fc3edd1c42d5a133b445a22b4dd65749c56dd065c614452b2c0e9876b444b8072d92eb2cc23c5346220dfd350c0b
              else
                0x9b72d15c224294ff19b7114cb90c3b87c2db53403783203b62760a66478a08a9152727fc4075f75614599b2d1be6881c00e70daf7bfdf3538b231085a3a96951bb515a051fec40a6a718b6f8172c7f3c4632aecde01ae238f0665088286f11ab006742df9c15e50d
        else
          if q < 73 then
            if q < 71 then
              0x4a60626c8d6f68f420197ae46e8db993ed9c7af1495eb0538dea031ca866eaea660a3d9e2327a3785045eae371d15927514677d0b8dbcdcd140868a3b24c1dec979185d8dce30bc39107ce550b06b4980e50f6cb83063e905854f173c3a1aa5a404506006c0d73b4
            else
              if q < 72 then
                0xee52e4540f3e9c241dca376005ecb4dce978d8ac4db6cc3037d28b80d81aea008d1d4bd05290362833725e6ffe19b9a89c6010fc9c17ce75d0ce3b532462ec08c0c68dd540f98d9b402f18db87e2f2268e93b88c26c0482b2a2cb10c925f2a396ebf0a345a712b3
              else
                0x9c184a05736b37e70eef2ee13d5a3d4ab1b447ba1ec568a598961b5840c3df8d1b3037ed882e355af4029edad1408694987da08329aadc1af23431ab934081efb43e08f371995597e3dfe94f331bbd7a1693fa03070486def77208c5488f449d7c573fc4a98aa29a
          else
            if q < 75 then
              if q < 74 then
                0x3fcb2c612e68e5405fd8279347b069534d8015ebc023f69860c7121899835c58e6d6154c75caeb3f560aa5a36bd48d88fc693434a07da9503340c89c459e4b31623a6da3a6ae55230bab009a2ab8afec0ee4d17a17ea8a4c6ab69b27ec46aaba79d4f13805301498
              else
                0x87a0064f8b68834bc525c2ac07bc441248253dd9d334621726234d640080dc718589caa9436c5d896bba6b8d4a54959c2272974121ad64843af33005a92cf796640a4478a6a568aaf53e0d4f0d2f0bcd44c444a6dc774129f969b2bb0a054b7e837a422526fe80e3
            else
              if q < 76 then
                0xbf599c6d324bf97d8b522dabcc53db26532479649f8b3f10b1d0c5e18e9d237248a0c9f9c54b177339599322432ac30160db61ca6e61cc8a1948038e92e103b9988789c0eba57ae6b35d4aff8eefbb9a1760ba705505379031e26fa6701b035f039706bd8abf52b7
              else
                0x52bb7be9398371cf97c29ccaec88dd8e58361e87ec821c43668562165320257919a31a2045c02c423a73026f183b5855d2bca894011822c7155bf075a5e10e4aae9dc88011e531d500c6313145e1c12a7f0b867db2a1c4fe0496e66e0ac209fcb6cb73b4fa3b1654
    else
      if q < 90 then
        if q < 83 then
          if q < 80 then
            if q < 78 then
              0x9f5ae91cc8833279919521098bbb39186b4160e9760cea6ad18a52d003cfa6d938b0b9d411cd6512886af05a4a068f01768df690619ba7d23f2dea34d106c88b398ff3f006647154e18fb12b663363a31e701934ca9759f4cd660d1b66080c02b765d580a0b94245
            else
              if q < 79 then
                0xb1ace2013594aa3c403ce222a2a028e731c08b0868a5729f6e6abbda98cdb1793c2f56891638f4070d2661c86487d0d80dc3927712cc6e273ade70f6042833f3e068691b1b5b4870b64d94adee746a6c850b18e61bab9450ee232f4a05010fd65b99ea09b31bf152
              else
                0x5d3d1cc2382daa8018a4c92ba362f844859a1b548558170f51da5b24fb8d406fcaa55b495661fa16bbf907842b03afa266522cab7c6320b246f1d7718fd9dc95e812637baa74d8015ec662cc4e8a39b14ded8235e34e479159eb613c58072ad906451811dd2a1429
          else
            if q < 81 then
              0xa1fe3e9818fe9932061a11014290db2787e94fa5e1dab9812d049bc2910dc78b203d83e11dea359f8ac68e5830e52887452522c8ad5aeb83928d308fb04f1f8ab521cd329bb912679c84588af2ba2ce3508f240da2f782f45e6cbe4564dfc8847a4bf54d9a1426b6
            else
              if q < 82 then
                0xa8361291c16a1656d65e43c05307d03606be30a3708f22ff6c7e04d80d16149fb6abb3d9bbe856a142d5303805a93eb899e7f151024bdecdbb570a050d10aeedbc70f65d7030cd78e8cb61f24ceb4369118def45e1d0b4fecca425570e3cdad55b22269370f74510
              else
                0xc2035065aee9b07844258e738646615c5638a43bfaaf106cacf1bb233816a0db61cadf465988bda83bbac38903ca87e1b9c5f6083b82c52778119a1a9e1ab194b0abc647d172c3656fdcef0bb4908d9c471510df68fd15d729d452abd14e11e8eed0952d9d4f80cd
        else
          if q < 86 then
            if q < 84 then
              0x97184c0ec43e68455f706b90992df4149d4f7463d4bdcd404a9a798cc6b06418a92435489bd1fd599d58683f0e268dc8269c2a6cb16149d3108cda01dee6d124b533e5a3e42e5475629fd0f866278084abe64d86244f0198cad07ba128ec2ac8bf1c044e346a2f29
            else
              if q < 85 then
                0x93c56a910036928c3ab5d056e8434099edca2fb5dad4c864a19bcb3946b2828f0b126301b227c0544d5052c8a232b63ae61d27d616ebead4ed546427b164cb6dd1200b8762032a778fcf1482d6ab7bc0849fbee8ba19c2425c8644633d778412823424bc6b3325ac
              else
                0x564052efd48f0ab59b5209824c35b6053022e4ad7882b27acac61858ad09b03892e5770efa45236b5845a8cab154c4a92a2d1af577448c50b75da56c90877935d37fcdc23e44ce0973281b2b8e6858843886e9431a5de7185763229fb44b2fb08585bde75b8934e
          else
            if q < 88 then
              if q < 87 then
                0x41fd3d704385f5de04a49479300c01f94c8616b3c8ce067cd3ca933c0801cd8ca8d004d01651c159b08802a6ce3ca455f8a90691a2d92203f885b91d9ef5a0b3cd5be884f2c31fb5cbc3baed71d69913dd9c5767fc3e2c1d1f95105280d1e4f8561ac1d5fcd57406
              else
                0x20d104068d0fec269ea05c42fc5f7dde7130c4f1e32d2ec24e0726cd159ad6cda1a78f611749e8225227267f932a0c079e26909ab3663b5c8a8aa3c652c502f2394a5217315d5d471c2eedd4b5df373b1ae5f438d2d4292183c1f48cf237c0b8304666440ecf68b5
            else
              if q < 89 then
                0x687c9ecef3882a265d210a66818bc520da597423024249c243c1507182e4f2411362d2fc102f4dbeec96ac4a6f1865a5122e375b0ac4594b88e845c60060a3d5bb41eddd53f578e4649aa4a753f43fe19a498219ca3b13d23d269014207563bf61f8f6587460b3ab
              else
                0xbb90a9c12d27a3e321aaaa0dbd60359db2975db1f1b40dc5cfe67e81feeec0cd06d9a12006e79ba76c3c115e08f83c06fcc114a47292b1223ae222a2aa897416c4b8422c9619057c2a2f869df1b539d1d8e0b95c574f36928c75be9ff2ab31eebaf8a72fc8f6652a
      else
        if q < 96 then
          if q < 93 then
            if q < 91 then
              0x5191a6dc281ad5b91150df3265bf34dc63ec0a6bf2c6f4f5763b8639bf4f9c5961adc2c22c729ac936669d840eaa5ed8ccb5ea645c03eea67b594c3330a4bd9083b30affa7317510e9057caf65c8bc58862828b1f61a9af91700b3ae38498196a217f82e2956f4d0
            else
              if q < 92 then
                0xb3f05e8bcf5b5ae03009c58ff9743b4b46423f8bbbcd29b1cf9d78c42d45d29871f7beeda10875c530780767153a5617330442fab2c3e983e4122294abbd31f70b7608fd5c7cf4e48146b4be2f3863b5af091d46e82986c873a5b2b63c81029582344a94049a6e3b
              else
                0x716a77e893556cc52636854bad4e4a6d8e66e5830ec36d0150f759c4999f6039469349af09e2bb38fc96dd5867ac51c2ccdfd6459a0c10ceeb83c3dacc7b1ff71855e996a584427abacd8594cc697bbbd61e90e9c438995dfba53b24926f14eb46a1e8d14c9076ca
          else
            if q < 94 then
              0x49c92743fef5d0d3664e0aca49b3c38287e45f80ea6194ce6fc612bd074d08db847f4aaeed23765b535872b4c484272c45d4185384e0d0a38cc8e2dab555862f540c151121def863ad31b0658c5ea6398e1cdc12f350a6f8d983745cc15619a98bb3a242e2774e76
            else
              if q < 95 then
                0x39239b677787f62bdeeaba107a40053b06376dc4be435cf1d1e086ed3c2156513566cc9c0eb2e923935d0335402a2aa4bc47ce733449c9cc7e1402a85d02404a033c7d6c00bd4df9f15f5dba8ba586a95a9a389b830918fb0ab1b27dcdad100866e4ca346972c6ca
              else
                0xc0d53208e284503e2cdd55ee414fcb53ce1229d79946fd03e6dacc0ad3eb000e27099bbd0dc9c627586891b370c129b4c923b7cb816138a70e2978f9ad733375bc64a06c0d7e24d91518d44b800c99581aa328a8209b1141ae60f46b405a99dcc96815c109896e0c
        else
          if q < 99 then
            if q < 97 then
              0x82fc07ec2a4e6abe9b657fadc717359d012a6706481a54a4014db248ed717a407c021f8c43c274a7e9c4294f73a06a5e3e100818c3b4f2e6bc27a8f5c274a22cc6c41cf92eb07f103823400413ccb2b0075cbe603c05ba26b1429f83f4e3d7927e798741aa6484d7
            else
              if q < 98 then
                0x6c25509f78b0b7e620863eaea93b0b5805535149909d4ed4d6e1b010a6477c5e59e3a4b98495fb09ca1e72b0a3f2aaaf54da649e31010ff2a185c3a103e6dbec1053102d8ca5545ca351a24e41a3c728f3cb7a772afc89d702067ec824ec550d5353cf872ce5723a
              else
                0x5ba940a7016f16a5ae0a6e682f99dc47a81c1dabc54ded90ec239e04bf315b99c304c5f8f441357a212f6ef8881ad619b099a3611968cd5cd071a9ee20f8606b1835c49bc32f720a8c1df15e756f55f469eab4a6a2a238d2d4642a5370efd51abee206b05981ee0f
          else
            if q < 101 then
              if q < 100 then
                0x65463fa4aab1960e8cd2352431194004a2bb6f0a039fdcefc28b056d57a3b8ba2906e4a6d9b36005b9e69a00ec43e68eb01bc55d69cb0b71f03af8359778add809374baa96981859865b44bab7538e38742f677b57121f550aa7b230c9ee5f66eb3be3ae4ea99839
              else
                0x1598bf46d023bad72384cce8a06ce8b810e081eb0317bb33a8cb18037944352a275d1ac9806a13963aaab13c0613f95cf0f02e4c6c2aae8bfb427bab0805007873664a94948ae9a0404edc19f4513231de80f516857043ade4a45c47210f300099e34151c244c9a0
            else
              if q < 102 then
                0x16902169b37963fb6679a7b6e45045858eaf2b478145415a393abb13798112d36aa721522591d9278975cadaf0e9110c1871878aa8a8e92b0aa3e731d86de3c0aa705d216aa732a15c60a7242654ca7ac3a0526bcc33a1f257e1931248263068801590ae6c3d37c6
              else
                0x19a01e3d4e42b73f9c781eb333e4804ba65e2b38e4b7dc051ea7c9a96dfd33d815233a4b4c3e1133a093088710deebf57f50f08bb374

def tableInverse (r : ℕ) : ℕ := ((invWord (r/64)) >>> (13*(r%64))) % 8192

def back (x : ℕ) : Bool := tableInverse (valN x % 6561) == x

/-- Check values in a half-open interval. -/
def every (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (start+n) && every f start n

theorem every_sound {f : ℕ → Bool} {start count : ℕ} (ok : every f start count = true)
    {x : ℕ} (lo : start≤x) (hi : x<start+count) : f x = true := by
  induction count with
  | zero => omega
  | succ n ih =>
    simp only [every,Bool.and_eq_true] at ok
    by_cases h : x=start+n
    · simpa [h] using ok.1
    · exact ih ok.2 (by omega)

private theorem c0 : every back 0 64 = true := by decide +kernel
private theorem b0 {x : ℕ} (lo : 0≤x) (hi : x<64) : back x = true := every_sound c0 lo hi
private theorem c1 : every back 64 64 = true := by decide +kernel
private theorem b1 {x : ℕ} (lo : 64≤x) (hi : x<128) : back x = true := every_sound c1 lo hi
private theorem c2 : every back 128 64 = true := by decide +kernel
private theorem b2 {x : ℕ} (lo : 128≤x) (hi : x<192) : back x = true := every_sound c2 lo hi
private theorem c3 : every back 192 64 = true := by decide +kernel
private theorem b3 {x : ℕ} (lo : 192≤x) (hi : x<256) : back x = true := every_sound c3 lo hi
private theorem c4 : every back 256 64 = true := by decide +kernel
private theorem b4 {x : ℕ} (lo : 256≤x) (hi : x<320) : back x = true := every_sound c4 lo hi
private theorem c5 : every back 320 64 = true := by decide +kernel
private theorem b5 {x : ℕ} (lo : 320≤x) (hi : x<384) : back x = true := every_sound c5 lo hi
private theorem c6 : every back 384 64 = true := by decide +kernel
private theorem b6 {x : ℕ} (lo : 384≤x) (hi : x<448) : back x = true := every_sound c6 lo hi
private theorem c7 : every back 448 64 = true := by decide +kernel
private theorem b7 {x : ℕ} (lo : 448≤x) (hi : x<512) : back x = true := every_sound c7 lo hi
private theorem c8 : every back 512 64 = true := by decide +kernel
private theorem b8 {x : ℕ} (lo : 512≤x) (hi : x<576) : back x = true := every_sound c8 lo hi
private theorem c9 : every back 576 64 = true := by decide +kernel
private theorem b9 {x : ℕ} (lo : 576≤x) (hi : x<640) : back x = true := every_sound c9 lo hi
private theorem c10 : every back 640 64 = true := by decide +kernel
private theorem b10 {x : ℕ} (lo : 640≤x) (hi : x<704) : back x = true := every_sound c10 lo hi
private theorem c11 : every back 704 64 = true := by decide +kernel
private theorem b11 {x : ℕ} (lo : 704≤x) (hi : x<768) : back x = true := every_sound c11 lo hi
private theorem c12 : every back 768 64 = true := by decide +kernel
private theorem b12 {x : ℕ} (lo : 768≤x) (hi : x<832) : back x = true := every_sound c12 lo hi
private theorem c13 : every back 832 64 = true := by decide +kernel
private theorem b13 {x : ℕ} (lo : 832≤x) (hi : x<896) : back x = true := every_sound c13 lo hi
private theorem c14 : every back 896 64 = true := by decide +kernel
private theorem b14 {x : ℕ} (lo : 896≤x) (hi : x<960) : back x = true := every_sound c14 lo hi
private theorem c15 : every back 960 64 = true := by decide +kernel
private theorem b15 {x : ℕ} (lo : 960≤x) (hi : x<1024) : back x = true := every_sound c15 lo hi
private theorem c16 : every back 1024 64 = true := by decide +kernel
private theorem b16 {x : ℕ} (lo : 1024≤x) (hi : x<1088) : back x = true := every_sound c16 lo hi
private theorem c17 : every back 1088 64 = true := by decide +kernel
private theorem b17 {x : ℕ} (lo : 1088≤x) (hi : x<1152) : back x = true := every_sound c17 lo hi
private theorem c18 : every back 1152 64 = true := by decide +kernel
private theorem b18 {x : ℕ} (lo : 1152≤x) (hi : x<1216) : back x = true := every_sound c18 lo hi
private theorem c19 : every back 1216 64 = true := by decide +kernel
private theorem b19 {x : ℕ} (lo : 1216≤x) (hi : x<1280) : back x = true := every_sound c19 lo hi
private theorem c20 : every back 1280 64 = true := by decide +kernel
private theorem b20 {x : ℕ} (lo : 1280≤x) (hi : x<1344) : back x = true := every_sound c20 lo hi
private theorem c21 : every back 1344 64 = true := by decide +kernel
private theorem b21 {x : ℕ} (lo : 1344≤x) (hi : x<1408) : back x = true := every_sound c21 lo hi
private theorem c22 : every back 1408 64 = true := by decide +kernel
private theorem b22 {x : ℕ} (lo : 1408≤x) (hi : x<1472) : back x = true := every_sound c22 lo hi
private theorem c23 : every back 1472 64 = true := by decide +kernel
private theorem b23 {x : ℕ} (lo : 1472≤x) (hi : x<1536) : back x = true := every_sound c23 lo hi
private theorem c24 : every back 1536 64 = true := by decide +kernel
private theorem b24 {x : ℕ} (lo : 1536≤x) (hi : x<1600) : back x = true := every_sound c24 lo hi
private theorem c25 : every back 1600 64 = true := by decide +kernel
private theorem b25 {x : ℕ} (lo : 1600≤x) (hi : x<1664) : back x = true := every_sound c25 lo hi
private theorem c26 : every back 1664 64 = true := by decide +kernel
private theorem b26 {x : ℕ} (lo : 1664≤x) (hi : x<1728) : back x = true := every_sound c26 lo hi
private theorem c27 : every back 1728 64 = true := by decide +kernel
private theorem b27 {x : ℕ} (lo : 1728≤x) (hi : x<1792) : back x = true := every_sound c27 lo hi
private theorem c28 : every back 1792 64 = true := by decide +kernel
private theorem b28 {x : ℕ} (lo : 1792≤x) (hi : x<1856) : back x = true := every_sound c28 lo hi
private theorem c29 : every back 1856 64 = true := by decide +kernel
private theorem b29 {x : ℕ} (lo : 1856≤x) (hi : x<1920) : back x = true := every_sound c29 lo hi
private theorem c30 : every back 1920 64 = true := by decide +kernel
private theorem b30 {x : ℕ} (lo : 1920≤x) (hi : x<1984) : back x = true := every_sound c30 lo hi
private theorem c31 : every back 1984 64 = true := by decide +kernel
private theorem b31 {x : ℕ} (lo : 1984≤x) (hi : x<2048) : back x = true := every_sound c31 lo hi
private theorem c32 : every back 2048 64 = true := by decide +kernel
private theorem b32 {x : ℕ} (lo : 2048≤x) (hi : x<2112) : back x = true := every_sound c32 lo hi
private theorem c33 : every back 2112 64 = true := by decide +kernel
private theorem b33 {x : ℕ} (lo : 2112≤x) (hi : x<2176) : back x = true := every_sound c33 lo hi
private theorem c34 : every back 2176 64 = true := by decide +kernel
private theorem b34 {x : ℕ} (lo : 2176≤x) (hi : x<2240) : back x = true := every_sound c34 lo hi
private theorem c35 : every back 2240 64 = true := by decide +kernel
private theorem b35 {x : ℕ} (lo : 2240≤x) (hi : x<2304) : back x = true := every_sound c35 lo hi
private theorem c36 : every back 2304 64 = true := by decide +kernel
private theorem b36 {x : ℕ} (lo : 2304≤x) (hi : x<2368) : back x = true := every_sound c36 lo hi
private theorem c37 : every back 2368 64 = true := by decide +kernel
private theorem b37 {x : ℕ} (lo : 2368≤x) (hi : x<2432) : back x = true := every_sound c37 lo hi
private theorem c38 : every back 2432 64 = true := by decide +kernel
private theorem b38 {x : ℕ} (lo : 2432≤x) (hi : x<2496) : back x = true := every_sound c38 lo hi
private theorem c39 : every back 2496 64 = true := by decide +kernel
private theorem b39 {x : ℕ} (lo : 2496≤x) (hi : x<2560) : back x = true := every_sound c39 lo hi
private theorem c40 : every back 2560 64 = true := by decide +kernel
private theorem b40 {x : ℕ} (lo : 2560≤x) (hi : x<2624) : back x = true := every_sound c40 lo hi
private theorem c41 : every back 2624 64 = true := by decide +kernel
private theorem b41 {x : ℕ} (lo : 2624≤x) (hi : x<2688) : back x = true := every_sound c41 lo hi
private theorem c42 : every back 2688 64 = true := by decide +kernel
private theorem b42 {x : ℕ} (lo : 2688≤x) (hi : x<2752) : back x = true := every_sound c42 lo hi
private theorem c43 : every back 2752 64 = true := by decide +kernel
private theorem b43 {x : ℕ} (lo : 2752≤x) (hi : x<2816) : back x = true := every_sound c43 lo hi
private theorem c44 : every back 2816 64 = true := by decide +kernel
private theorem b44 {x : ℕ} (lo : 2816≤x) (hi : x<2880) : back x = true := every_sound c44 lo hi
private theorem c45 : every back 2880 64 = true := by decide +kernel
private theorem b45 {x : ℕ} (lo : 2880≤x) (hi : x<2944) : back x = true := every_sound c45 lo hi
private theorem c46 : every back 2944 64 = true := by decide +kernel
private theorem b46 {x : ℕ} (lo : 2944≤x) (hi : x<3008) : back x = true := every_sound c46 lo hi
private theorem c47 : every back 3008 64 = true := by decide +kernel
private theorem b47 {x : ℕ} (lo : 3008≤x) (hi : x<3072) : back x = true := every_sound c47 lo hi
private theorem c48 : every back 3072 64 = true := by decide +kernel
private theorem b48 {x : ℕ} (lo : 3072≤x) (hi : x<3136) : back x = true := every_sound c48 lo hi
private theorem c49 : every back 3136 64 = true := by decide +kernel
private theorem b49 {x : ℕ} (lo : 3136≤x) (hi : x<3200) : back x = true := every_sound c49 lo hi
private theorem c50 : every back 3200 64 = true := by decide +kernel
private theorem b50 {x : ℕ} (lo : 3200≤x) (hi : x<3264) : back x = true := every_sound c50 lo hi
private theorem c51 : every back 3264 64 = true := by decide +kernel
private theorem b51 {x : ℕ} (lo : 3264≤x) (hi : x<3328) : back x = true := every_sound c51 lo hi
private theorem c52 : every back 3328 64 = true := by decide +kernel
private theorem b52 {x : ℕ} (lo : 3328≤x) (hi : x<3392) : back x = true := every_sound c52 lo hi
private theorem c53 : every back 3392 64 = true := by decide +kernel
private theorem b53 {x : ℕ} (lo : 3392≤x) (hi : x<3456) : back x = true := every_sound c53 lo hi
private theorem c54 : every back 3456 64 = true := by decide +kernel
private theorem b54 {x : ℕ} (lo : 3456≤x) (hi : x<3520) : back x = true := every_sound c54 lo hi
private theorem c55 : every back 3520 64 = true := by decide +kernel
private theorem b55 {x : ℕ} (lo : 3520≤x) (hi : x<3584) : back x = true := every_sound c55 lo hi
private theorem c56 : every back 3584 64 = true := by decide +kernel
private theorem b56 {x : ℕ} (lo : 3584≤x) (hi : x<3648) : back x = true := every_sound c56 lo hi
private theorem c57 : every back 3648 64 = true := by decide +kernel
private theorem b57 {x : ℕ} (lo : 3648≤x) (hi : x<3712) : back x = true := every_sound c57 lo hi
private theorem c58 : every back 3712 64 = true := by decide +kernel
private theorem b58 {x : ℕ} (lo : 3712≤x) (hi : x<3776) : back x = true := every_sound c58 lo hi
private theorem c59 : every back 3776 64 = true := by decide +kernel
private theorem b59 {x : ℕ} (lo : 3776≤x) (hi : x<3840) : back x = true := every_sound c59 lo hi
private theorem c60 : every back 3840 64 = true := by decide +kernel
private theorem b60 {x : ℕ} (lo : 3840≤x) (hi : x<3904) : back x = true := every_sound c60 lo hi
private theorem c61 : every back 3904 64 = true := by decide +kernel
private theorem b61 {x : ℕ} (lo : 3904≤x) (hi : x<3968) : back x = true := every_sound c61 lo hi
private theorem c62 : every back 3968 64 = true := by decide +kernel
private theorem b62 {x : ℕ} (lo : 3968≤x) (hi : x<4032) : back x = true := every_sound c62 lo hi
private theorem c63 : every back 4032 64 = true := by decide +kernel
private theorem b63 {x : ℕ} (lo : 4032≤x) (hi : x<4096) : back x = true := every_sound c63 lo hi
private theorem c64 : every back 4096 64 = true := by decide +kernel
private theorem b64 {x : ℕ} (lo : 4096≤x) (hi : x<4160) : back x = true := every_sound c64 lo hi
private theorem c65 : every back 4160 64 = true := by decide +kernel
private theorem b65 {x : ℕ} (lo : 4160≤x) (hi : x<4224) : back x = true := every_sound c65 lo hi
private theorem c66 : every back 4224 64 = true := by decide +kernel
private theorem b66 {x : ℕ} (lo : 4224≤x) (hi : x<4288) : back x = true := every_sound c66 lo hi
private theorem c67 : every back 4288 64 = true := by decide +kernel
private theorem b67 {x : ℕ} (lo : 4288≤x) (hi : x<4352) : back x = true := every_sound c67 lo hi
private theorem c68 : every back 4352 64 = true := by decide +kernel
private theorem b68 {x : ℕ} (lo : 4352≤x) (hi : x<4416) : back x = true := every_sound c68 lo hi
private theorem c69 : every back 4416 64 = true := by decide +kernel
private theorem b69 {x : ℕ} (lo : 4416≤x) (hi : x<4480) : back x = true := every_sound c69 lo hi
private theorem c70 : every back 4480 64 = true := by decide +kernel
private theorem b70 {x : ℕ} (lo : 4480≤x) (hi : x<4544) : back x = true := every_sound c70 lo hi
private theorem c71 : every back 4544 64 = true := by decide +kernel
private theorem b71 {x : ℕ} (lo : 4544≤x) (hi : x<4608) : back x = true := every_sound c71 lo hi
private theorem c72 : every back 4608 64 = true := by decide +kernel
private theorem b72 {x : ℕ} (lo : 4608≤x) (hi : x<4672) : back x = true := every_sound c72 lo hi
private theorem c73 : every back 4672 64 = true := by decide +kernel
private theorem b73 {x : ℕ} (lo : 4672≤x) (hi : x<4736) : back x = true := every_sound c73 lo hi
private theorem c74 : every back 4736 64 = true := by decide +kernel
private theorem b74 {x : ℕ} (lo : 4736≤x) (hi : x<4800) : back x = true := every_sound c74 lo hi
private theorem c75 : every back 4800 64 = true := by decide +kernel
private theorem b75 {x : ℕ} (lo : 4800≤x) (hi : x<4864) : back x = true := every_sound c75 lo hi
private theorem c76 : every back 4864 64 = true := by decide +kernel
private theorem b76 {x : ℕ} (lo : 4864≤x) (hi : x<4928) : back x = true := every_sound c76 lo hi
private theorem c77 : every back 4928 64 = true := by decide +kernel
private theorem b77 {x : ℕ} (lo : 4928≤x) (hi : x<4992) : back x = true := every_sound c77 lo hi
private theorem c78 : every back 4992 64 = true := by decide +kernel
private theorem b78 {x : ℕ} (lo : 4992≤x) (hi : x<5056) : back x = true := every_sound c78 lo hi
private theorem c79 : every back 5056 64 = true := by decide +kernel
private theorem b79 {x : ℕ} (lo : 5056≤x) (hi : x<5120) : back x = true := every_sound c79 lo hi
private theorem c80 : every back 5120 64 = true := by decide +kernel
private theorem b80 {x : ℕ} (lo : 5120≤x) (hi : x<5184) : back x = true := every_sound c80 lo hi
private theorem c81 : every back 5184 64 = true := by decide +kernel
private theorem b81 {x : ℕ} (lo : 5184≤x) (hi : x<5248) : back x = true := every_sound c81 lo hi
private theorem c82 : every back 5248 64 = true := by decide +kernel
private theorem b82 {x : ℕ} (lo : 5248≤x) (hi : x<5312) : back x = true := every_sound c82 lo hi
private theorem c83 : every back 5312 64 = true := by decide +kernel
private theorem b83 {x : ℕ} (lo : 5312≤x) (hi : x<5376) : back x = true := every_sound c83 lo hi
private theorem c84 : every back 5376 64 = true := by decide +kernel
private theorem b84 {x : ℕ} (lo : 5376≤x) (hi : x<5440) : back x = true := every_sound c84 lo hi
private theorem c85 : every back 5440 64 = true := by decide +kernel
private theorem b85 {x : ℕ} (lo : 5440≤x) (hi : x<5504) : back x = true := every_sound c85 lo hi
private theorem c86 : every back 5504 64 = true := by decide +kernel
private theorem b86 {x : ℕ} (lo : 5504≤x) (hi : x<5568) : back x = true := every_sound c86 lo hi
private theorem c87 : every back 5568 64 = true := by decide +kernel
private theorem b87 {x : ℕ} (lo : 5568≤x) (hi : x<5632) : back x = true := every_sound c87 lo hi
private theorem c88 : every back 5632 64 = true := by decide +kernel
private theorem b88 {x : ℕ} (lo : 5632≤x) (hi : x<5696) : back x = true := every_sound c88 lo hi
private theorem c89 : every back 5696 64 = true := by decide +kernel
private theorem b89 {x : ℕ} (lo : 5696≤x) (hi : x<5760) : back x = true := every_sound c89 lo hi
private theorem c90 : every back 5760 64 = true := by decide +kernel
private theorem b90 {x : ℕ} (lo : 5760≤x) (hi : x<5824) : back x = true := every_sound c90 lo hi
private theorem c91 : every back 5824 64 = true := by decide +kernel
private theorem b91 {x : ℕ} (lo : 5824≤x) (hi : x<5888) : back x = true := every_sound c91 lo hi
private theorem c92 : every back 5888 64 = true := by decide +kernel
private theorem b92 {x : ℕ} (lo : 5888≤x) (hi : x<5952) : back x = true := every_sound c92 lo hi
private theorem c93 : every back 5952 64 = true := by decide +kernel
private theorem b93 {x : ℕ} (lo : 5952≤x) (hi : x<6016) : back x = true := every_sound c93 lo hi
private theorem c94 : every back 6016 64 = true := by decide +kernel
private theorem b94 {x : ℕ} (lo : 6016≤x) (hi : x<6080) : back x = true := every_sound c94 lo hi
private theorem c95 : every back 6080 64 = true := by decide +kernel
private theorem b95 {x : ℕ} (lo : 6080≤x) (hi : x<6144) : back x = true := every_sound c95 lo hi
private theorem c96 : every back 6144 64 = true := by decide +kernel
private theorem b96 {x : ℕ} (lo : 6144≤x) (hi : x<6208) : back x = true := every_sound c96 lo hi
private theorem c97 : every back 6208 64 = true := by decide +kernel
private theorem b97 {x : ℕ} (lo : 6208≤x) (hi : x<6272) : back x = true := every_sound c97 lo hi
private theorem c98 : every back 6272 64 = true := by decide +kernel
private theorem b98 {x : ℕ} (lo : 6272≤x) (hi : x<6336) : back x = true := every_sound c98 lo hi
private theorem c99 : every back 6336 64 = true := by decide +kernel
private theorem b99 {x : ℕ} (lo : 6336≤x) (hi : x<6400) : back x = true := every_sound c99 lo hi
private theorem c100 : every back 6400 64 = true := by decide +kernel
private theorem b100 {x : ℕ} (lo : 6400≤x) (hi : x<6464) : back x = true := every_sound c100 lo hi
private theorem c101 : every back 6464 24 = true := by decide +kernel
private theorem b101 {x : ℕ} (lo : 6464≤x) (hi : x<6488) : back x = true := every_sound c101 lo hi
private theorem cover1to3 {x : ℕ} (lo : 64≤x) (hi : x<192) : back x = true := by
  by_cases h : x < 128
  · exact b1 lo h
  · exact b2 (by omega) hi
private theorem cover0to3 {x : ℕ} (lo : 0≤x) (hi : x<192) : back x = true := by
  by_cases h : x < 64
  · exact b0 lo h
  · exact cover1to3 (by omega) hi
private theorem cover4to6 {x : ℕ} (lo : 256≤x) (hi : x<384) : back x = true := by
  by_cases h : x < 320
  · exact b4 lo h
  · exact b5 (by omega) hi
private theorem cover3to6 {x : ℕ} (lo : 192≤x) (hi : x<384) : back x = true := by
  by_cases h : x < 256
  · exact b3 lo h
  · exact cover4to6 (by omega) hi
private theorem cover0to6 {x : ℕ} (lo : 0≤x) (hi : x<384) : back x = true := by
  by_cases h : x < 192
  · exact cover0to3 lo h
  · exact cover3to6 (by omega) hi
private theorem cover7to9 {x : ℕ} (lo : 448≤x) (hi : x<576) : back x = true := by
  by_cases h : x < 512
  · exact b7 lo h
  · exact b8 (by omega) hi
private theorem cover6to9 {x : ℕ} (lo : 384≤x) (hi : x<576) : back x = true := by
  by_cases h : x < 448
  · exact b6 lo h
  · exact cover7to9 (by omega) hi
private theorem cover10to12 {x : ℕ} (lo : 640≤x) (hi : x<768) : back x = true := by
  by_cases h : x < 704
  · exact b10 lo h
  · exact b11 (by omega) hi
private theorem cover9to12 {x : ℕ} (lo : 576≤x) (hi : x<768) : back x = true := by
  by_cases h : x < 640
  · exact b9 lo h
  · exact cover10to12 (by omega) hi
private theorem cover6to12 {x : ℕ} (lo : 384≤x) (hi : x<768) : back x = true := by
  by_cases h : x < 576
  · exact cover6to9 lo h
  · exact cover9to12 (by omega) hi
private theorem cover0to12 {x : ℕ} (lo : 0≤x) (hi : x<768) : back x = true := by
  by_cases h : x < 384
  · exact cover0to6 lo h
  · exact cover6to12 (by omega) hi
private theorem cover13to15 {x : ℕ} (lo : 832≤x) (hi : x<960) : back x = true := by
  by_cases h : x < 896
  · exact b13 lo h
  · exact b14 (by omega) hi
private theorem cover12to15 {x : ℕ} (lo : 768≤x) (hi : x<960) : back x = true := by
  by_cases h : x < 832
  · exact b12 lo h
  · exact cover13to15 (by omega) hi
private theorem cover16to18 {x : ℕ} (lo : 1024≤x) (hi : x<1152) : back x = true := by
  by_cases h : x < 1088
  · exact b16 lo h
  · exact b17 (by omega) hi
private theorem cover15to18 {x : ℕ} (lo : 960≤x) (hi : x<1152) : back x = true := by
  by_cases h : x < 1024
  · exact b15 lo h
  · exact cover16to18 (by omega) hi
private theorem cover12to18 {x : ℕ} (lo : 768≤x) (hi : x<1152) : back x = true := by
  by_cases h : x < 960
  · exact cover12to15 lo h
  · exact cover15to18 (by omega) hi
private theorem cover19to21 {x : ℕ} (lo : 1216≤x) (hi : x<1344) : back x = true := by
  by_cases h : x < 1280
  · exact b19 lo h
  · exact b20 (by omega) hi
private theorem cover18to21 {x : ℕ} (lo : 1152≤x) (hi : x<1344) : back x = true := by
  by_cases h : x < 1216
  · exact b18 lo h
  · exact cover19to21 (by omega) hi
private theorem cover21to23 {x : ℕ} (lo : 1344≤x) (hi : x<1472) : back x = true := by
  by_cases h : x < 1408
  · exact b21 lo h
  · exact b22 (by omega) hi
private theorem cover23to25 {x : ℕ} (lo : 1472≤x) (hi : x<1600) : back x = true := by
  by_cases h : x < 1536
  · exact b23 lo h
  · exact b24 (by omega) hi
private theorem cover21to25 {x : ℕ} (lo : 1344≤x) (hi : x<1600) : back x = true := by
  by_cases h : x < 1472
  · exact cover21to23 lo h
  · exact cover23to25 (by omega) hi
private theorem cover18to25 {x : ℕ} (lo : 1152≤x) (hi : x<1600) : back x = true := by
  by_cases h : x < 1344
  · exact cover18to21 lo h
  · exact cover21to25 (by omega) hi
private theorem cover12to25 {x : ℕ} (lo : 768≤x) (hi : x<1600) : back x = true := by
  by_cases h : x < 1152
  · exact cover12to18 lo h
  · exact cover18to25 (by omega) hi
private theorem cover0to25 {x : ℕ} (lo : 0≤x) (hi : x<1600) : back x = true := by
  by_cases h : x < 768
  · exact cover0to12 lo h
  · exact cover12to25 (by omega) hi
private theorem cover26to28 {x : ℕ} (lo : 1664≤x) (hi : x<1792) : back x = true := by
  by_cases h : x < 1728
  · exact b26 lo h
  · exact b27 (by omega) hi
private theorem cover25to28 {x : ℕ} (lo : 1600≤x) (hi : x<1792) : back x = true := by
  by_cases h : x < 1664
  · exact b25 lo h
  · exact cover26to28 (by omega) hi
private theorem cover29to31 {x : ℕ} (lo : 1856≤x) (hi : x<1984) : back x = true := by
  by_cases h : x < 1920
  · exact b29 lo h
  · exact b30 (by omega) hi
private theorem cover28to31 {x : ℕ} (lo : 1792≤x) (hi : x<1984) : back x = true := by
  by_cases h : x < 1856
  · exact b28 lo h
  · exact cover29to31 (by omega) hi
private theorem cover25to31 {x : ℕ} (lo : 1600≤x) (hi : x<1984) : back x = true := by
  by_cases h : x < 1792
  · exact cover25to28 lo h
  · exact cover28to31 (by omega) hi
private theorem cover32to34 {x : ℕ} (lo : 2048≤x) (hi : x<2176) : back x = true := by
  by_cases h : x < 2112
  · exact b32 lo h
  · exact b33 (by omega) hi
private theorem cover31to34 {x : ℕ} (lo : 1984≤x) (hi : x<2176) : back x = true := by
  by_cases h : x < 2048
  · exact b31 lo h
  · exact cover32to34 (by omega) hi
private theorem cover34to36 {x : ℕ} (lo : 2176≤x) (hi : x<2304) : back x = true := by
  by_cases h : x < 2240
  · exact b34 lo h
  · exact b35 (by omega) hi
private theorem cover36to38 {x : ℕ} (lo : 2304≤x) (hi : x<2432) : back x = true := by
  by_cases h : x < 2368
  · exact b36 lo h
  · exact b37 (by omega) hi
private theorem cover34to38 {x : ℕ} (lo : 2176≤x) (hi : x<2432) : back x = true := by
  by_cases h : x < 2304
  · exact cover34to36 lo h
  · exact cover36to38 (by omega) hi
private theorem cover31to38 {x : ℕ} (lo : 1984≤x) (hi : x<2432) : back x = true := by
  by_cases h : x < 2176
  · exact cover31to34 lo h
  · exact cover34to38 (by omega) hi
private theorem cover25to38 {x : ℕ} (lo : 1600≤x) (hi : x<2432) : back x = true := by
  by_cases h : x < 1984
  · exact cover25to31 lo h
  · exact cover31to38 (by omega) hi
private theorem cover39to41 {x : ℕ} (lo : 2496≤x) (hi : x<2624) : back x = true := by
  by_cases h : x < 2560
  · exact b39 lo h
  · exact b40 (by omega) hi
private theorem cover38to41 {x : ℕ} (lo : 2432≤x) (hi : x<2624) : back x = true := by
  by_cases h : x < 2496
  · exact b38 lo h
  · exact cover39to41 (by omega) hi
private theorem cover42to44 {x : ℕ} (lo : 2688≤x) (hi : x<2816) : back x = true := by
  by_cases h : x < 2752
  · exact b42 lo h
  · exact b43 (by omega) hi
private theorem cover41to44 {x : ℕ} (lo : 2624≤x) (hi : x<2816) : back x = true := by
  by_cases h : x < 2688
  · exact b41 lo h
  · exact cover42to44 (by omega) hi
private theorem cover38to44 {x : ℕ} (lo : 2432≤x) (hi : x<2816) : back x = true := by
  by_cases h : x < 2624
  · exact cover38to41 lo h
  · exact cover41to44 (by omega) hi
private theorem cover45to47 {x : ℕ} (lo : 2880≤x) (hi : x<3008) : back x = true := by
  by_cases h : x < 2944
  · exact b45 lo h
  · exact b46 (by omega) hi
private theorem cover44to47 {x : ℕ} (lo : 2816≤x) (hi : x<3008) : back x = true := by
  by_cases h : x < 2880
  · exact b44 lo h
  · exact cover45to47 (by omega) hi
private theorem cover47to49 {x : ℕ} (lo : 3008≤x) (hi : x<3136) : back x = true := by
  by_cases h : x < 3072
  · exact b47 lo h
  · exact b48 (by omega) hi
private theorem cover49to51 {x : ℕ} (lo : 3136≤x) (hi : x<3264) : back x = true := by
  by_cases h : x < 3200
  · exact b49 lo h
  · exact b50 (by omega) hi
private theorem cover47to51 {x : ℕ} (lo : 3008≤x) (hi : x<3264) : back x = true := by
  by_cases h : x < 3136
  · exact cover47to49 lo h
  · exact cover49to51 (by omega) hi
private theorem cover44to51 {x : ℕ} (lo : 2816≤x) (hi : x<3264) : back x = true := by
  by_cases h : x < 3008
  · exact cover44to47 lo h
  · exact cover47to51 (by omega) hi
private theorem cover38to51 {x : ℕ} (lo : 2432≤x) (hi : x<3264) : back x = true := by
  by_cases h : x < 2816
  · exact cover38to44 lo h
  · exact cover44to51 (by omega) hi
private theorem cover25to51 {x : ℕ} (lo : 1600≤x) (hi : x<3264) : back x = true := by
  by_cases h : x < 2432
  · exact cover25to38 lo h
  · exact cover38to51 (by omega) hi
private theorem cover0to51 {x : ℕ} (lo : 0≤x) (hi : x<3264) : back x = true := by
  by_cases h : x < 1600
  · exact cover0to25 lo h
  · exact cover25to51 (by omega) hi
private theorem cover52to54 {x : ℕ} (lo : 3328≤x) (hi : x<3456) : back x = true := by
  by_cases h : x < 3392
  · exact b52 lo h
  · exact b53 (by omega) hi
private theorem cover51to54 {x : ℕ} (lo : 3264≤x) (hi : x<3456) : back x = true := by
  by_cases h : x < 3328
  · exact b51 lo h
  · exact cover52to54 (by omega) hi
private theorem cover55to57 {x : ℕ} (lo : 3520≤x) (hi : x<3648) : back x = true := by
  by_cases h : x < 3584
  · exact b55 lo h
  · exact b56 (by omega) hi
private theorem cover54to57 {x : ℕ} (lo : 3456≤x) (hi : x<3648) : back x = true := by
  by_cases h : x < 3520
  · exact b54 lo h
  · exact cover55to57 (by omega) hi
private theorem cover51to57 {x : ℕ} (lo : 3264≤x) (hi : x<3648) : back x = true := by
  by_cases h : x < 3456
  · exact cover51to54 lo h
  · exact cover54to57 (by omega) hi
private theorem cover58to60 {x : ℕ} (lo : 3712≤x) (hi : x<3840) : back x = true := by
  by_cases h : x < 3776
  · exact b58 lo h
  · exact b59 (by omega) hi
private theorem cover57to60 {x : ℕ} (lo : 3648≤x) (hi : x<3840) : back x = true := by
  by_cases h : x < 3712
  · exact b57 lo h
  · exact cover58to60 (by omega) hi
private theorem cover61to63 {x : ℕ} (lo : 3904≤x) (hi : x<4032) : back x = true := by
  by_cases h : x < 3968
  · exact b61 lo h
  · exact b62 (by omega) hi
private theorem cover60to63 {x : ℕ} (lo : 3840≤x) (hi : x<4032) : back x = true := by
  by_cases h : x < 3904
  · exact b60 lo h
  · exact cover61to63 (by omega) hi
private theorem cover57to63 {x : ℕ} (lo : 3648≤x) (hi : x<4032) : back x = true := by
  by_cases h : x < 3840
  · exact cover57to60 lo h
  · exact cover60to63 (by omega) hi
private theorem cover51to63 {x : ℕ} (lo : 3264≤x) (hi : x<4032) : back x = true := by
  by_cases h : x < 3648
  · exact cover51to57 lo h
  · exact cover57to63 (by omega) hi
private theorem cover64to66 {x : ℕ} (lo : 4096≤x) (hi : x<4224) : back x = true := by
  by_cases h : x < 4160
  · exact b64 lo h
  · exact b65 (by omega) hi
private theorem cover63to66 {x : ℕ} (lo : 4032≤x) (hi : x<4224) : back x = true := by
  by_cases h : x < 4096
  · exact b63 lo h
  · exact cover64to66 (by omega) hi
private theorem cover67to69 {x : ℕ} (lo : 4288≤x) (hi : x<4416) : back x = true := by
  by_cases h : x < 4352
  · exact b67 lo h
  · exact b68 (by omega) hi
private theorem cover66to69 {x : ℕ} (lo : 4224≤x) (hi : x<4416) : back x = true := by
  by_cases h : x < 4288
  · exact b66 lo h
  · exact cover67to69 (by omega) hi
private theorem cover63to69 {x : ℕ} (lo : 4032≤x) (hi : x<4416) : back x = true := by
  by_cases h : x < 4224
  · exact cover63to66 lo h
  · exact cover66to69 (by omega) hi
private theorem cover70to72 {x : ℕ} (lo : 4480≤x) (hi : x<4608) : back x = true := by
  by_cases h : x < 4544
  · exact b70 lo h
  · exact b71 (by omega) hi
private theorem cover69to72 {x : ℕ} (lo : 4416≤x) (hi : x<4608) : back x = true := by
  by_cases h : x < 4480
  · exact b69 lo h
  · exact cover70to72 (by omega) hi
private theorem cover72to74 {x : ℕ} (lo : 4608≤x) (hi : x<4736) : back x = true := by
  by_cases h : x < 4672
  · exact b72 lo h
  · exact b73 (by omega) hi
private theorem cover74to76 {x : ℕ} (lo : 4736≤x) (hi : x<4864) : back x = true := by
  by_cases h : x < 4800
  · exact b74 lo h
  · exact b75 (by omega) hi
private theorem cover72to76 {x : ℕ} (lo : 4608≤x) (hi : x<4864) : back x = true := by
  by_cases h : x < 4736
  · exact cover72to74 lo h
  · exact cover74to76 (by omega) hi
private theorem cover69to76 {x : ℕ} (lo : 4416≤x) (hi : x<4864) : back x = true := by
  by_cases h : x < 4608
  · exact cover69to72 lo h
  · exact cover72to76 (by omega) hi
private theorem cover63to76 {x : ℕ} (lo : 4032≤x) (hi : x<4864) : back x = true := by
  by_cases h : x < 4416
  · exact cover63to69 lo h
  · exact cover69to76 (by omega) hi
private theorem cover51to76 {x : ℕ} (lo : 3264≤x) (hi : x<4864) : back x = true := by
  by_cases h : x < 4032
  · exact cover51to63 lo h
  · exact cover63to76 (by omega) hi
private theorem cover77to79 {x : ℕ} (lo : 4928≤x) (hi : x<5056) : back x = true := by
  by_cases h : x < 4992
  · exact b77 lo h
  · exact b78 (by omega) hi
private theorem cover76to79 {x : ℕ} (lo : 4864≤x) (hi : x<5056) : back x = true := by
  by_cases h : x < 4928
  · exact b76 lo h
  · exact cover77to79 (by omega) hi
private theorem cover80to82 {x : ℕ} (lo : 5120≤x) (hi : x<5248) : back x = true := by
  by_cases h : x < 5184
  · exact b80 lo h
  · exact b81 (by omega) hi
private theorem cover79to82 {x : ℕ} (lo : 5056≤x) (hi : x<5248) : back x = true := by
  by_cases h : x < 5120
  · exact b79 lo h
  · exact cover80to82 (by omega) hi
private theorem cover76to82 {x : ℕ} (lo : 4864≤x) (hi : x<5248) : back x = true := by
  by_cases h : x < 5056
  · exact cover76to79 lo h
  · exact cover79to82 (by omega) hi
private theorem cover83to85 {x : ℕ} (lo : 5312≤x) (hi : x<5440) : back x = true := by
  by_cases h : x < 5376
  · exact b83 lo h
  · exact b84 (by omega) hi
private theorem cover82to85 {x : ℕ} (lo : 5248≤x) (hi : x<5440) : back x = true := by
  by_cases h : x < 5312
  · exact b82 lo h
  · exact cover83to85 (by omega) hi
private theorem cover85to87 {x : ℕ} (lo : 5440≤x) (hi : x<5568) : back x = true := by
  by_cases h : x < 5504
  · exact b85 lo h
  · exact b86 (by omega) hi
private theorem cover87to89 {x : ℕ} (lo : 5568≤x) (hi : x<5696) : back x = true := by
  by_cases h : x < 5632
  · exact b87 lo h
  · exact b88 (by omega) hi
private theorem cover85to89 {x : ℕ} (lo : 5440≤x) (hi : x<5696) : back x = true := by
  by_cases h : x < 5568
  · exact cover85to87 lo h
  · exact cover87to89 (by omega) hi
private theorem cover82to89 {x : ℕ} (lo : 5248≤x) (hi : x<5696) : back x = true := by
  by_cases h : x < 5440
  · exact cover82to85 lo h
  · exact cover85to89 (by omega) hi
private theorem cover76to89 {x : ℕ} (lo : 4864≤x) (hi : x<5696) : back x = true := by
  by_cases h : x < 5248
  · exact cover76to82 lo h
  · exact cover82to89 (by omega) hi
private theorem cover90to92 {x : ℕ} (lo : 5760≤x) (hi : x<5888) : back x = true := by
  by_cases h : x < 5824
  · exact b90 lo h
  · exact b91 (by omega) hi
private theorem cover89to92 {x : ℕ} (lo : 5696≤x) (hi : x<5888) : back x = true := by
  by_cases h : x < 5760
  · exact b89 lo h
  · exact cover90to92 (by omega) hi
private theorem cover93to95 {x : ℕ} (lo : 5952≤x) (hi : x<6080) : back x = true := by
  by_cases h : x < 6016
  · exact b93 lo h
  · exact b94 (by omega) hi
private theorem cover92to95 {x : ℕ} (lo : 5888≤x) (hi : x<6080) : back x = true := by
  by_cases h : x < 5952
  · exact b92 lo h
  · exact cover93to95 (by omega) hi
private theorem cover89to95 {x : ℕ} (lo : 5696≤x) (hi : x<6080) : back x = true := by
  by_cases h : x < 5888
  · exact cover89to92 lo h
  · exact cover92to95 (by omega) hi
private theorem cover96to98 {x : ℕ} (lo : 6144≤x) (hi : x<6272) : back x = true := by
  by_cases h : x < 6208
  · exact b96 lo h
  · exact b97 (by omega) hi
private theorem cover95to98 {x : ℕ} (lo : 6080≤x) (hi : x<6272) : back x = true := by
  by_cases h : x < 6144
  · exact b95 lo h
  · exact cover96to98 (by omega) hi
private theorem cover98to100 {x : ℕ} (lo : 6272≤x) (hi : x<6400) : back x = true := by
  by_cases h : x < 6336
  · exact b98 lo h
  · exact b99 (by omega) hi
private theorem cover100to102 {x : ℕ} (lo : 6400≤x) (hi : x<6488) : back x = true := by
  by_cases h : x < 6464
  · exact b100 lo h
  · exact b101 (by omega) hi
private theorem cover98to102 {x : ℕ} (lo : 6272≤x) (hi : x<6488) : back x = true := by
  by_cases h : x < 6400
  · exact cover98to100 lo h
  · exact cover100to102 (by omega) hi
private theorem cover95to102 {x : ℕ} (lo : 6080≤x) (hi : x<6488) : back x = true := by
  by_cases h : x < 6272
  · exact cover95to98 lo h
  · exact cover98to102 (by omega) hi
private theorem cover89to102 {x : ℕ} (lo : 5696≤x) (hi : x<6488) : back x = true := by
  by_cases h : x < 6080
  · exact cover89to95 lo h
  · exact cover95to102 (by omega) hi
private theorem cover76to102 {x : ℕ} (lo : 4864≤x) (hi : x<6488) : back x = true := by
  by_cases h : x < 5696
  · exact cover76to89 lo h
  · exact cover89to102 (by omega) hi
private theorem cover51to102 {x : ℕ} (lo : 3264≤x) (hi : x<6488) : back x = true := by
  by_cases h : x < 4864
  · exact cover51to76 lo h
  · exact cover76to102 (by omega) hi
private theorem cover0to102 {x : ℕ} (lo : 0≤x) (hi : x<6488) : back x = true := by
  by_cases h : x < 3264
  · exact cover0to51 lo h
  · exact cover51to102 (by omega) hi

theorem lookup_checked (x : Fin 6488) : tableInverse (valN x.val % 6561) = x.val :=
  beq_iff_eq.mp (cover0to102 (Nat.zero_le _) x.isLt)

#print axioms lookup_checked
end A057905Ternary
