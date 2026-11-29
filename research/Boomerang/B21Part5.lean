import research.Boomerang.B21Part4

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_160 : verify mark21 false (1) 462 ⟨971385872866743499127424,965194980306343335166464⟩ 9=true :=
  by decide +kernel
theorem cert21_161 : verify mark21 false (1) 462 ⟨2089166624039704188672,2098044818707151071296⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_159 cert21_160
theorem cert21_162 : verify mark21 false (1) 462 ⟨2102556994900848885168,2084625401488390008864⟩ 10=true :=
  by decide +kernel
theorem cert21_163 : verify mark21 false (1) 462 ⟨4512176193697813872,4541222551314179808⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_161 cert21_162
theorem cert21_164 : verify mark21 false (1) 462 ⟨9829486041805584,9745339194060624⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_158 cert21_163
theorem cert21_165 : verify mark21 false (1) 462 ⟨969373060556927013275904,967216622063766719109696⟩ 10=true :=
  by decide +kernel
theorem cert21_166 : verify mark21 false (1) 462 ⟨969310300674340155296304,967279518084927518212896⟩ 9=true :=
  by decide +kernel
theorem cert21_167 : verify mark21 false (1) 462 ⟨2093678610573436186608,2093542471999495063008⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_165 cert21_166
theorem cert21_168 : verify mark21 false (1) 462 ⟨2098064435491619123760,2089147133361316067424⟩ 10=true :=
  by decide +kernel
theorem cert21_169 : verify mark21 false (1) 462 ⟨4521963492124060752,4531477212120119184⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_167 cert21_168
theorem cert21_170 : verify mark21 false (1) 462 ⟨2102566782199275132048,2084615656149195948240⟩ 10=true :=
  by decide +kernel
theorem cert21_171 : verify mark21 false (1) 462 ⟨2089156899930796348884,2098054627099385097528⟩ 9=true :=
  by decide +kernel
theorem cert21_172 : verify mark21 false (1) 462 ⟨4541243781600400644,4512155099890034520⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_170 cert21_171
theorem cert21_173 : verify mark21 false (1) 462 ⟨9766569480281460,9808392234026232⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_169 cert21_172
theorem cert21_174 : verify mark21 false (1) 462 ⟨21230286220836,21093807779352⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_164 cert21_173
theorem cert21_175 : verify mark21 false (1) 462 ⟨45657592596,45854174520⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_149 cert21_174
theorem cert21_176 : verify mark21 false (1) 462 ⟨99251460,98611128⟩ 19=true :=
  join (by decide +kernel) rfl rfl cert21_108 cert21_175
theorem cert21_177 : verify mark21 false (1) 462 ⟨208677961675306326151566858240,205559586841338417996779175936⟩ 10=true :=
  by decide +kernel
theorem cert21_178 : verify mark21 false (1) 462 ⟨206010307680093080504341005312,208233027504654078493565171712⟩ 9=true :=
  by decide +kernel
theorem cert21_179 : verify mark21 false (1) 462 ⟨450720838754662507561829376,444934170652247658001686528⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_177 cert21_178
theorem cert21_180 : verify mark21 false (1) 462 ⟨445907672335752473460708864,449757777779224742068319232⟩ 10=true :=
  by decide +kernel
theorem cert21_181 : verify mark21 false (1) 462 ⟨973501683504815459022336,963060975437765493510144⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_179 cert21_180
theorem cert21_182 : verify mark21 false (1) 462 ⟨446877004924125523701144576,448794716803786976574809088⟩ 10=true :=
  by decide +kernel
theorem cert21_183 : verify mark21 false (1) 462 ⟨449759880413718116381846784,445905587788186590851415552⟩ 9=true :=
  by decide +kernel
theorem cert21_184 : verify mark21 false (1) 462 ⟨965163609931139807037696,971417135938932849729024⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_182 cert21_183
theorem cert21_185 : verify mark21 false (1) 462 ⟨2102634493374313527552,2084547565882609293312⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_181 cert21_184
theorem cert21_186 : verify mark21 false (1) 462 ⟨447842168417366808722993664,447831655828349211081298944⟩ 10=true :=
  by decide +kernel
theorem cert21_187 : verify mark21 false (1) 462 ⟨448798913048758288480611840,446872835828993758482557952⟩ 9=true :=
  by decide +kernel
theorem cert21_188 : verify mark21 false (1) 462 ⟨967257220409077399312896,969332588373050240435712⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_186 cert21_187
theorem cert21_189 : verify mark21 false (1) 462 ⟨971421677329594442700672,965159097923421446411520⟩ 10=true :=
  by decide +kernel
theorem cert21_190 : verify mark21 false (1) 462 ⟨2089088956544202264960,2098122485655952901376⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_188 cert21_189
theorem cert21_191 : verify mark21 false (1) 462 ⟨4541390661592971648,4512007718360626176⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_185 cert21_190
theorem cert21_192 : verify mark21 false (1) 462 ⟨448803162815476328526256128,446868594852911445587788800⟩ 10=true :=
  by decide +kernel
theorem cert21_193 : verify mark21 false (1) 462 ⟨447837936659783023858124544,447835914774669160895113728⟩ 9=true :=
  by decide +kernel
theorem cert21_194 : verify mark21 false (1) 462 ⟨969341806871578270335744,967248040807167631142400⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_192 cert21_193
theorem cert21_195 : verify mark21 false (1) 462 ⟨969341651621872481094912,967248196393640678060544⟩ 10=true :=
  by decide +kernel
theorem cert21_196 : verify mark21 false (1) 462 ⟨2093610814704849952512,2093610477937592275200⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_194 cert21_195
theorem cert21_197 : verify mark21 false (1) 462 ⟨971426199187755090388224,965154585915703085785344⟩ 10=true :=
  by decide +kernel
theorem cert21_198 : verify mark21 false (1) 462 ⟨967252718210069885267520,969337119997461360765312⟩ 9=true :=
  by decide +kernel
theorem cert21_199 : verify mark21 false (1) 462 ⟨2098132294366799482176,2089079190293729622912⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_197 cert21_198

end A256174Search
