-- Records of the search.
import SubcubicPacking.Records15

namespace SubcubicPacking.Search
set_option maxRecDepth 100000
open Ty

def s59_5 : St := { ty := [T,X,X,L,T,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6)] }
theorem r59_5 : Refuted (types [10, 2, 2, 3, 4, 3, 2, 1]) 10 s59_5 :=
  .mk [] (.grow 5 (.red 12669063 (.red 12701829 (.grow 4 (.red 12669063 (.grow 6 (.red 71422085 (.red 71422085 (.red 606126593 (.red 8873132834 (.red 12701829 (.red 71422085 (.red 242198545059 (.red 242198545059 (.red 8873132834 (.red 71422085 (.red 71422085 (.red 18586247974994564 (.red 18590612467073665 (.red 8873132834 (.red 71422085 (.red 71422085 .nil)))))))))))))))) (.red 1679934114 (.red 1621217569 (.grow 5 (.red 12701829 (.red 12701829 (.red 1621217442 (.grow 6 (.red 1625379105 (.red 15257733 (.red 1625379361 (.red 606126593 (.grow 6 (.red 71422085 (.red 15274117 (.red 215300457125 (.red 9196126852 (.red 15274117 (.red 15274117 (.red 8929788580 (.red 9196126852 (.red 15274117 (.red 71422085 (.red 215300457123 (.red 9196126852 (.red 71422085 (.red 15274117 (.red 71422085 .nil))))))))))))))) (.red 1625379361 (.red 15257733 (.red 2379052996398481925 (.red 2379615911998455941 (.red 1680412933 (.red 15257733 (.red 15257733 (.red 1271138799915399 (.red 1834055198855559 (.red 69292423 (.red 15257733 (.red 1625379361 (.red 2379052996398449157 (.red 2379615911998423173 (.red 1680380421 (.red 1625379105 (.red 15257733 (.red 1625379361 .nil))))))))))))))))))))))) (.red 1621217442 .nil))))) (.red 1621217569 .nil)))))) .nil))) .nil) (all_nil) (by decide +kernel)
def s59_6 : St := { ty := [T,X,X,X,T,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6)] }
theorem r59_6 : Refuted (types [10, 2, 2, 3, 4, 3, 2, 1]) 10 s59_6 :=
  .mk [] (.grow 1 (.grow 1 (.red 4755585 (.red 543707393 (.red 543707393 (.red 4755585 .nil)))) (.red 103624560769 (.grow 2 (.red 104157171845 (.red 13264002515585 (.red 13264004596353 .nil))) (.grow 2 (.red 104157171845 (.red 13264002515585 (.red 13264004596353 .nil))) (.grow 1 (.red 4739329 (.red 543707393 (.grow 2 (.red 104157171845 (.red 9131053219 (.red 13264002515585 (.red 9131053219 (.red 13264004596353 (.red 9131053219 .nil)))))) (.grow 2 (.red 104157171845 (.red 9131053219 (.red 13264002515585 (.red 9131053219 (.red 13264004596353 (.red 9131053219 .nil)))))) (.grow 0 (.red 610828449 (.red 606638465 (.red 608747681 (.red 606638465 (.grow 4 (.red 13332117541026 (.red 17661721858433 (.red 17661721858561 (.red 78385811873 (.red 8908643517057 (.red 78117376545 (.red 8908643517057 (.red 78117376545 (.red 78385811873 .nil))))))))) (.red 608747681 (.red 610828449 .nil))))))) .nil))))) .nil))))) .nil) (all_nil) (by decide +kernel)
def s59_7 : St := { ty := [T,X,X,X,L,T,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6)] }
theorem r59_7 : Refuted (types [10, 2, 2, 3, 4, 3, 2, 1]) 10 s59_7 :=
  .mk [] (.grow 1 (.grow 1 (.red 4755585 (.red 543707393 (.red 543707393 (.red 4755585 .nil)))) (.red 103624560769 (.red 103685358209 (.grow 2 (.red 104157171845 (.red 103624560769 (.red 13264004596353 .nil))) (.grow 1 (.red 4739329 (.red 543707393 (.red 103685358209 (.grow 2 (.red 104157171845 (.red 9131053219 (.red 103624560769 (.red 9131053219 (.red 9131053219 (.red 13264004596353 (.red 9131053219 .nil))))))) (.grow 0 (.red 610828449 (.red 606638465 (.red 608747681 (.red 606638465 (.grow 5 (.red 78385811873 (.red 1139240956609153 (.red 78117376545 (.red 1139240956609153 (.red 78117376545 (.red 78385811873 .nil)))))) (.red 608747681 (.red 610828449 .nil))))))) .nil))))) .nil))))) .nil) (all_nil) (by decide +kernel)
theorem row59 : Row [10, 2, 2, 3, 4, 3, 2, 1] :=
  ⟨[s59_0,s59_1,s59_2,s59_3,s59_4,s59_5,s59_6,s59_7],by decide +kernel,(all_cons r59_0 (all_cons r59_1 (all_cons r59_2 (all_cons r59_3 (all_cons r59_4 (all_cons r59_5 (all_cons r59_6 (all_cons r59_7 all_nil))))))))⟩
def s2_0 : St := { ty := [], pa := [] }
theorem r2_0 : Refuted (types [6, 0, 0, 0, 5, 4, 4, 1]) 6 s2_0 :=
  .mk [] (.site .A (.grow 0 (.grow 0 (.grow 1 (.site .A (.grow 3 (.grow 3 (.red 69783844 (.red 69783845 .nil)) (.grow 3 (.red 73961636 (.red 69800229 .nil)) (.grow 3 (.red 73961637 (.red 76058789 .nil)) .nil))) .nil) (.grow 2 (.red 69800227 (.red 73961636 (.grow 3 (.red 76075173 .nil) .nil))) (.grow 2 (.red 71880868 (.site .B (.grow 4 .nil .nil) (.grow 3 (.red 73961636 (.red 74010788 .nil)) (.red 73994402 .nil)))) (.grow 2 (.red 73961636 (.grow 4 (.red 73961637 (.red 71897253 .nil)) (.red 73961636 (.site .A (.grow 5 (.grow 5 (.red 1315674018339 .nil) (.grow 5 (.red 1315671937571 .nil) .nil)) .nil) .nil)))) (.grow 2 (.grow 4 (.red 69800229 .nil) (.red 73994402 (.site .A (.grow 5 (.grow 5 (.red 1281582715300 .nil) (.grow 5 (.red 1281580634532 .nil) .nil)) .nil) (.red 73994402 .nil)))) .nil))))) (.grow 1 (.grow 3 (.red 73961636 (.grow 4 (.red 71880869 (.red 76058789 .nil)) (.red 73961636 (.site .A (.grow 5 (.grow 5 (.red 1315403502243 .nil) (.grow 5 (.red 1315405583011 .nil) .nil)) .nil) .nil)))) (.grow 3 (.grow 4 (.red 69783845 .nil) (.red 71897251 (.site .A (.grow 5 (.grow 5 (.red 1247222976933 .nil) (.grow 5 (.red 1247220896165 .nil) .nil)) .nil) (.red 71897251 .nil)))) (.site .A (.grow 4 (.grow 4 (.grow 5 (.red 69800358 .nil) (.red 69783845 .nil)) (.grow 4 (.grow 5 (.red 69816742 .nil) (.red 69800229 .nil)) (.grow 4 (.red 73961637 (.red 76058789 .nil)) (.grow 4 (.grow 6 (.red 69816614 .nil) (.red 69783845 (.site .A (.grow 7 .nil .nil) (.red 69783845 .nil)))) (.grow 4 (.grow 6 (.red 69800230 .nil) (.red 69800229 (.site .A (.grow 7 .nil .nil) (.red 69800229 .nil)))) (.grow 4 (.red 73961637 (.red 76058789 (.red 73961637 (.red 76058789 .nil)))) .nil)))))) .nil) (.site .A (.grow 4 (.grow 4 (.grow 5 .nil .nil) (.grow 4 (.grow 5 (.site .C (.cut 0 (.red 136941989 (.red 136941989 (.red 17528607011 (.red 136941989 (.red 17528606883 (.red 136941989 (.red 17528607011 (.cut 3 (.red 17528591011 (.red 17528591011 (.red 17792852134 (.red 17522266662 (.red 17792852134 (.red 17522266662 (.red 287016095420965 .nil))))))) (.red 136941989 (.red 136941989 (.red 17528607011 (.red 17528606883 .nil)))))))))))) .nil) .nil) .nil) (.grow 4 (.grow 6 (.site .C (.cut 0 (.red 136941861 (.red 17528607138 (.red 136941861 (.red 136941861 (.red 17528606882 (.red 136941861 (.red 17528607138 (.cut 3 (.red 17528591010 (.red 17792852134 (.red 17528591010 (.red 17520185894 (.red 17792852134 (.red 17520185894 (.red 287016361759269 .nil))))))) (.red 136941861 (.red 17528607138 (.red 136941861 (.red 17528606882 .nil)))))))))))) .nil) .nil) (.site .A (.grow 7 .nil .nil) .nil)) (.grow 4 (.grow 6 .nil (.site .A (.grow 7 .nil .nil) .nil)) .nil)))) .nil) .nil)))) .nil)) (.grow 0 (.grow 2 (.grow 3 (.grow 4 (.red 71880868 (.red 69800229 .nil)) (.red 69783844 (.site .A (.grow 5 (.grow 5 (.red 1281043764003 .nil) (.grow 5 (.red 1281045844771 .nil) .nil)) .nil) (.red 69783844 .nil)))) (.grow 3 (.grow 4 (.red 69783844 .nil) (.red 71880868 (.site .A (.grow 5 (.grow 5 (.red 1246954541478 .nil) (.grow 5 (.red 1246952460710 .nil) .nil)) .nil) (.red 71880868 .nil)))) (.site .A (.grow 4 (.grow 4 (.red 69783844 (.grow 5 (.red 69800357 .nil) .nil)) (.grow 4 (.red 73961636 (.red 69800229 .nil)) (.grow 4 (.grow 5 (.red 78172326 .nil) (.red 76058789 .nil)) (.grow 4 (.red 69783844 (.grow 6 (.red 78155942 .nil) (.red 69783844 (.site .A (.grow 7 .nil .nil) .nil)))) (.grow 4 (.red 73961636 (.red 69800229 (.red 73961636 (.red 69800229 .nil)))) (.grow 4 (.grow 6 (.red 69800229 .nil) (.red 76058789 (.site .A (.grow 7 .nil .nil) (.red 76058789 .nil)))) .nil)))))) .nil) (.site .A (.grow 4 (.grow 4 (.grow 5 .nil .nil) (.grow 4 (.grow 5 (.site .C (.cut 0 (.red 136925606 (.red 136925606 (.red 17526526243 (.red 136925606 (.red 17526526115 (.red 136925606 (.red 17526526243 (.cut 3 (.red 17526493987 (.red 17526493987 (.red 17792868517 (.red 17522266661 (.red 17792868517 (.red 17522266661 (.red 287016095404582 .nil))))))) (.red 136925606 (.red 136925606 (.red 17526526243 (.red 17526526115 .nil)))))))))))) .nil) .nil) .nil) (.grow 4 (.grow 6 (.site .C (.cut 0 (.red 136925478 (.red 17526526370 (.red 136925478 (.red 136925478 (.red 17526526114 (.red 136925478 (.red 17526526370 (.cut 3 (.red 17526493986 (.red 17792868517 (.red 17526493986 (.red 17520185893 (.red 17792868517 (.red 17520185893 (.red 287016361742886 .nil))))))) (.red 136925478 (.red 17526526370 (.red 136925478 (.red 17526526114 .nil)))))))))))) .nil) .nil) (.site .A (.grow 7 .nil .nil) .nil)) (.grow 4 (.grow 6 .nil (.site .A (.grow 7 .nil .nil) .nil)) .nil)))) .nil) .nil)))) (.site .A (.grow 3 (.grow 3 (.grow 4 (.red 69800229 (.grow 5 (.red 1212334772897 .nil) .nil)) (.grow 4 (.red 76058789 (.grow 5 (.red 1212332675873 .nil) .nil)) (.grow 4 (.grow 6 (.red 1177972953889 .nil) (.site .A (.grow 7 .nil .nil) .nil)) (.grow 4 (.grow 6 (.red 1177975050913 .nil) (.site .A (.grow 7 .nil .nil) .nil)) .nil)))) (.grow 3 (.grow 5 (.red 69800357 (.grow 4 (.red 1246426075809 .nil) .nil)) (.red 69783844 (.grow 4 (.grow 6 (.red 1246157623971 .nil) (.red 69800357 (.site .A (.grow 7 .nil .nil) (.red 69800357 .nil)))) (.red 69783844 .nil)))) (.grow 3 (.grow 5 (.red 76075173 (.grow 4 (.red 1246423978785 .nil) .nil)) (.red 73961636 (.grow 4 (.grow 6 (.red 1246155526947 .nil) (.red 76075173 (.site .A (.grow 7 .nil .nil) (.red 76075173 .nil)))) (.red 73961636 .nil)))) (.grow 3 (.grow 5 (.grow 6 (.red 1211797885604 .nil) (.red 69800229 (.site .A (.grow 7 .nil .nil) (.red 69800229 .nil)))) (.grow 5 (.grow 6 (.red 1211795788580 .nil) (.red 76058789 (.site .A (.grow 7 .nil .nil) (.red 76058789 .nil)))) (.site .A (.grow 6 (.grow 6 .nil (.grow 6 .nil .nil)) .nil) (.site .A (.grow 6 (.grow 6 .nil (.grow 6 .nil .nil)) .nil) .nil)))) (.grow 3 (.grow 5 (.grow 6 (.red 1177704534817 .nil) (.site .A (.grow 7 .nil .nil) .nil)) (.red 69783844 (.site .A (.grow 6 (.grow 6 .nil (.grow 6 .nil .nil)) .nil) (.red 69783844 .nil)))) (.grow 3 (.grow 5 (.grow 6 (.red 1177706631841 .nil) (.site .A (.grow 7 .nil .nil) .nil)) (.red 73961636 (.site .A (.grow 6 (.grow 6 .nil (.grow 6 .nil .nil)) .nil) (.red 73961636 .nil)))) .nil)))))) .nil) .nil)) .nil)) .nil) .nil) (all_nil) (by decide +kernel)
theorem row2 : Row [6, 0, 0, 0, 5, 4, 4, 1] :=
  ⟨[s2_0],by decide +kernel,(all_cons r2_0 all_nil)⟩
def s47_0 : St := { ty := [T,T,T,X,L], pa := [(0,1),(2,3),(3,4)] }
theorem r47_0 : Refuted (types [8, 3, 1, 1, 3, 3, 0, 1]) 8 s47_0 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1246082154657 (.red 1246082154657 .nil))))) (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1211720335649 (.red 1211720335649 .nil))))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1211451900194 (.red 78455001473 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1245813719202 (.red 78452920705 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1211451900194 (.red 78455001473 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1245813719202 (.red 78452920705 .nil)))) .nil)))))))))) (.red 4755585 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1246082154657 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1211720335649 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1211451900194 (.red 78455001473 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1245813719202 (.red 78452920705 .nil)))) .nil)))))))) (.red 4755585 .nil))))) (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 5 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 .nil)))))))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 .nil)) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) .nil)))) .nil))))))) .nil)) .nil) (all_nil) (by decide +kernel)
def s47_1 : St := { ty := [T,L,T,X,T], pa := [(0,1),(2,3),(3,4)] }
theorem r47_1 : Refuted (types [8, 3, 1, 1, 3, 3, 0, 1]) 8 s47_1 :=
  .mk [] (.grow 3 (.red 8441989 (.red 8474755 (.grow 2 (.red 8441989 (.red 1080119585 (.grow 3 (.red 8474755 (.red 1080119458 (.red 1080119458 .nil))) (.red 1080119585 (.grow 3 (.red 8474755 (.red 1080119458 .nil)) (.red 1080119585 (.grow 0 (.red 19157993954300321 (.red 71323778 (.red 71323778 (.grow 3 (.red 8474755 (.red 9397375138 (.red 19720943907721378 .nil))) (.red 19157993954300321 .nil))))) (.grow 0 (.red 19157993954300321 (.red 71323778 (.red 71323778 (.grow 3 (.red 8474755 (.red 9397375138 (.red 19720943907721378 .nil))) (.red 19157993954300321 .nil))))) (.grow 3 (.red 8474755 (.red 1145590147 (.grow 1 (.grow 0 (.red 1178165854499 (.red 74010786 (.red 1178165854499 .nil))) (.red 1142997668 (.red 146906091651 (.red 146910253187 (.red 9403682949 (.grow 0 (.red 74010786 (.red 1177628983589 (.red 1177628983589 .nil))) (.red 1142997666 (.grow 0 (.red 1134482199169 (.red 1143271358629 (.red 69243137 .nil))) (.grow 0 (.red 1143808229539 (.red 1134486393217 (.red 69243137 .nil))) (.grow 1 (.red 1169374089859 (.red 1177903222914 (.red 1169374089859 (.red 1169374089859 .nil)))) .nil)))))))))) .nil))) .nil))))))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 2 (.red 1080119713 (.grow 0 (.red 71323778 (.red 9128940065 (.red 1168575611169 (.red 9128940065 .nil)))) (.grow 0 (.red 71323778 (.red 9128940065 (.red 1168575611169 (.red 9128940065 .nil)))) (.red 1143525635 (.red 1080119713 (.red 1080119585 (.red 1080119713 .nil))))))) .nil))) .nil)))) .nil) (all_nil) (by decide +kernel)
def s47_2 : St := { ty := [T,X,T,T,L], pa := [(0,1),(1,2),(3,4)] }
theorem r47_2 : Refuted (types [8, 3, 1, 1, 3, 3, 0, 1]) 8 s47_2 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 4214915 (.red 539021601 (.grow 1 (.red 4247681 (.red 539021474 (.red 539021474 .nil))) (.red 539021601 (.grow 1 (.red 4247681 (.red 539021474 .nil)) (.red 539021601 (.grow 1 (.red 4247681 (.red 608719233 (.grow 4 (.grow 3 (.red 1178172146339 (.red 74010786 (.red 1178172146339 .nil))) (.red 606093732 (.red 78186614913 (.red 78190776449 (.red 9399455875 (.grow 3 (.red 74010786 (.red 1177635275429 (.red 1177635275429 .nil))) (.red 606093730 (.grow 3 (.red 1135287505540 (.red 1143277650469 (.red 69292292 .nil))) (.grow 3 (.red 1143814521379 (.red 1135291699588 (.red 69292292 .nil))) (.grow 4 (.red 1168837268097 (.red 1177898995845 (.red 1168837268097 (.red 1168837268097 .nil)))) .nil)))))))))) .nil))) (.grow 3 (.red 19149129953366433 (.red 71372933 (.red 71372933 (.grow 1 (.red 4247681 (.red 9403715746 (.red 19712079906787490 .nil))) (.red 19149129953366433 .nil))))) (.grow 3 (.red 19149129953366433 (.red 71372933 (.red 71372933 (.grow 1 (.red 4247681 (.red 9403715746 (.red 19712079906787490 .nil))) (.red 19149129953366433 .nil))))) .nil))))))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 539021729 (.red 606654721 (.grow 3 (.red 71372933 (.red 9135280673 (.red 1169380917921 (.red 9135280673 .nil)))) (.grow 3 (.red 71372933 (.red 9135280673 (.red 1169380917921 (.red 9135280673 .nil)))) (.red 539021729 (.red 539021601 (.red 539021729 .nil))))))) .nil))) .nil)))) .nil) (all_nil) (by decide +kernel)
def s47_3 : St := { ty := [T,X,L,T,T], pa := [(0,1),(1,2),(3,4)] }
theorem r47_3 : Refuted (types [8, 3, 1, 1, 3, 3, 0, 1]) 8 s47_3 :=
  .mk [] (.grow 3 (.grow 4 (.red 11047044 (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1246088446497 (.red 1246088446497 .nil))))) (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1211726627489 (.red 1211726627489 .nil))))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1211458192034 (.red 181534216580 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1245820011042 (.red 181532135812 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1211458192034 (.red 181534216580 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1245820011042 (.red 181532135812 .nil)))) .nil)))))))))) (.red 11047044 (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1246088446497 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1211726627489 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1211458192034 (.red 181534216580 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1245820011042 (.red 181532135812 .nil)))) .nil)))))))) (.red 11047044 .nil))))) (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 5 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 .nil)))))))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 .nil)) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) .nil)))) .nil))))))) .nil)) .nil) (all_nil) (by decide +kernel)
theorem row47 : Row [8, 3, 1, 1, 3, 3, 0, 1] :=
  ⟨[s47_0,s47_1,s47_2,s47_3],by decide +kernel,(all_cons r47_0 (all_cons r47_1 (all_cons r47_2 (all_cons r47_3 all_nil))))⟩
def s53_0 : St := { ty := [T,T,T,X,L], pa := [(0,1),(2,3),(3,4)] }
theorem r53_0 : Refuted (types [8, 3, 1, 1, 4, 2, 2, 1]) 8 s53_0 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1246082154657 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1211720335649 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1211451900194 .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1245813719202 .nil))) .nil)))))))) (.red 4755585 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1246082154657 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1211720335649 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1211451900194 .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1245813719202 .nil))) .nil)))))))) (.red 4755585 .nil))))) (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 5 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 .nil)))))))))))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 .nil)) .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 .nil)) (.grow 1 (.red 4788353 (.red 1143269294370 .nil)) .nil)))) .nil))))))) .nil)) .nil) (all_nil) (by decide +kernel)
def s53_1 : St := { ty := [T,L,T,X,T], pa := [(0,1),(2,3),(3,4)] }
theorem r53_1 : Refuted (types [8, 3, 1, 1, 4, 2, 2, 1]) 8 s53_1 :=
  .mk [] (.grow 3 (.red 8441989 (.red 8474755 (.grow 2 (.red 8441989 (.red 1080119585 (.grow 3 (.red 8474755 (.red 1080119458 .nil)) (.red 1080119585 (.grow 3 (.red 8474755 (.red 1080119458 .nil)) (.red 1080119585 (.grow 0 (.red 19157993954300321 (.red 71323778 (.red 71323778 (.grow 3 (.red 8474755 (.red 9397375138 .nil)) (.red 19157993954300321 .nil))))) (.grow 0 (.red 19157993954300321 (.red 71323778 (.red 71323778 (.grow 3 (.red 8474755 (.red 9397375138 .nil)) (.red 19157993954300321 .nil))))) (.grow 3 (.red 8474755 (.red 1145590147 (.grow 0 (.grow 1 (.red 1178167951523 (.red 9672118405 (.red 74010786 (.red 1142997667 (.red 1178167951523 .nil))))) (.red 146906091651 (.red 146910253187 (.grow 1 (.red 74010786 (.red 1142997669 (.red 1177631080613 (.red 9672118405 (.red 1177631080613 .nil))))) .nil)))) .nil))) .nil))))))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 2 (.red 1080119713 (.grow 0 (.red 71323778 (.red 9128940065 (.red 1168575611169 (.red 9128940065 .nil)))) (.grow 0 (.red 71323778 (.red 9128940065 (.red 1168575611169 (.red 9128940065 .nil)))) (.red 1143525635 (.red 1080119713 (.red 1080119585 (.red 1080119713 .nil))))))) .nil))) .nil)))) .nil) (all_nil) (by decide +kernel)
def s53_2 : St := { ty := [T,X,T,T,L], pa := [(0,1),(1,2),(3,4)] }
theorem r53_2 : Refuted (types [8, 3, 1, 1, 4, 2, 2, 1]) 8 s53_2 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 4214915 (.red 539021601 (.grow 1 (.red 4247681 (.red 539021474 .nil)) (.red 539021601 (.grow 1 (.red 4247681 (.red 539021474 .nil)) (.red 539021601 (.grow 1 (.red 4247681 (.red 608719233 (.grow 3 (.grow 4 (.red 1178174243363 (.red 9667891331 (.red 74010786 (.red 606093731 (.red 1178174243363 .nil))))) (.red 78186614913 (.red 78190776449 (.grow 4 (.red 74010786 (.red 606093733 (.red 1177637372453 (.red 9667891331 (.red 1177637372453 .nil))))) .nil)))) .nil))) (.grow 3 (.red 19149129953366433 (.red 71372933 (.red 71372933 (.grow 1 (.red 4247681 (.red 9403715746 .nil)) (.red 19149129953366433 .nil))))) (.grow 3 (.red 19149129953366433 (.red 71372933 (.red 71372933 (.grow 1 (.red 4247681 (.red 9403715746 .nil)) (.red 19149129953366433 .nil))))) .nil))))))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 539021729 (.red 606654721 (.grow 3 (.red 71372933 (.red 9135280673 (.red 1169380917921 (.red 9135280673 .nil)))) (.grow 3 (.red 71372933 (.red 9135280673 (.red 1169380917921 (.red 9135280673 .nil)))) (.red 539021729 (.red 539021601 (.red 539021729 .nil))))))) .nil))) .nil)))) .nil) (all_nil) (by decide +kernel)
def s53_3 : St := { ty := [T,X,L,T,T], pa := [(0,1),(1,2),(3,4)] }
theorem r53_3 : Refuted (types [8, 3, 1, 1, 4, 2, 2, 1]) 8 s53_3 :=
  .mk [] (.grow 3 (.grow 4 (.red 11047044 (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1246088446497 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1211726627489 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1211458192034 .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1245820011042 .nil))) .nil)))))))) (.red 11047044 (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1246088446497 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1211726627489 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1211458192034 .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1245820011042 .nil))) .nil)))))))) (.red 11047044 .nil))))) (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 5 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 .nil)))))))))))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 .nil)) .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 .nil)) (.grow 4 (.red 11079812 (.red 1143275586210 .nil)) .nil)))) .nil))))))) .nil)) .nil) (all_nil) (by decide +kernel)
theorem row53 : Row [8, 3, 1, 1, 4, 2, 2, 1] :=
  ⟨[s53_0,s53_1,s53_2,s53_3],by decide +kernel,(all_cons r53_0 (all_cons r53_1 (all_cons r53_2 (all_cons r53_3 all_nil))))⟩
def s61_0 : St := { ty := [T,T,L,L,L,X,X,X,X,L], pa := [(0,1),(2,3),(4,5),(5,6),(6,7),(7,8),(8,9)] }
theorem r61_0 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_0 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 .nil) .nil) .nil) (all_nil) (by decide +kernel)
def s61_1 : St := { ty := [T,T,L,X,L,L,X,X,X,L], pa := [(0,1),(2,3),(3,4),(5,6),(6,7),(7,8),(8,9)] }
theorem r61_1 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_1 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 .nil) .nil) .nil) (all_nil) (by decide +kernel)
def s61_2 : St := { ty := [T,T,L,X,X,L,L,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(6,7),(7,8),(8,9)] }
theorem r61_2 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_2 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 .nil) .nil) .nil) (all_nil) (by decide +kernel)
def s61_3 : St := { ty := [T,T,L,X,X,X,L,L,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(7,8),(8,9)] }
theorem r61_3 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_3 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 .nil) .nil) .nil) (all_nil) (by decide +kernel)
def s61_4 : St := { ty := [T,T,L,X,X,X,X,L,L,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7),(8,9)] }
theorem r61_4 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_4 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 .nil) .nil) .nil) (all_nil) (by decide +kernel)
def s61_5 : St := { ty := [T,L,T,L,L,X,X,X,X,L], pa := [(0,1),(2,3),(4,5),(5,6),(6,7),(7,8),(8,9)] }
theorem r61_5 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_5 :=
  .mk [] (.grow 0 (.grow 5 (.red 30994650449185 (.red 30994650449185 (.grow 5 (.red 1682034821 (.red 1682034821 (.red 9128939683 .nil))) (.grow 5 (.red 1682034821 (.red 1682034821 (.red 3413133756548385 .nil))) (.grow 5 (.red 1682034821 (.red 1682034821 (.red 27558406144673 .nil))) (.red 31062833513098 (.red 31062833513098 (.grow 5 (.red 1625854085 (.red 1625854085 (.red 9128939683 .nil))) (.grow 5 (.red 1625854085 (.red 1625854085 (.red 3967315318231178 .nil))) (.red 318112908042 (.grow 2 .nil .nil))))))))))) .nil) .nil) (all_nil) (by decide +kernel)
def s61_6 : St := { ty := [T,L,T,X,L,L,X,X,X,L], pa := [(0,1),(2,3),(3,4),(5,6),(6,7),(7,8),(8,9)] }
theorem r61_6 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_6 :=
  .mk [] (.grow 3 (.red 8441989 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_7 : St := { ty := [T,L,T,X,X,L,L,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(6,7),(7,8),(8,9)] }
theorem r61_7 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_7 :=
  .mk [] (.grow 3 (.red 1084280966 (.grow 3 (.red 8933635 (.red 8933638 (.red 1084788867 .nil))) (.grow 4 (.red 1350668419 (.red 172944278275 .nil)) (.grow 4 (.red 1350668419 (.red 172944278275 .nil)) (.grow 4 (.red 1350668419 (.red 172944278275 .nil)) (.red 1084330115 (.grow 2 (.red 8933635 (.red 138787980065 .nil)) .nil))))))) .nil) (all_nil) (by decide +kernel)
def s61_8 : St := { ty := [T,L,T,X,X,X,L,L,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(7,8),(8,9)] }
theorem r61_8 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_8 :=
  .mk [] (.grow 8 (.red 19009674 (.red 19042440 (.grow 8 (.red 19009674 (.red 19042440 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_9 : St := { ty := [T,L,T,X,X,X,X,L,L,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7),(8,9)] }
theorem r61_9 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_9 :=
  .mk [] (.grow 3 (.red 22129296852001 (.red 22197479948680 (.grow 3 (.red 1084788867 (.red 2832550061985928 .nil)) (.red 249389203976 (.grow 3 (.red 1084788867 (.red 2832550061985928 .nil)) (.grow 3 (.red 1084788867 (.red 2832550061985928 .nil)) (.grow 2 (.red 8933635 (.red 2841277370601634 .nil)) .nil))))))) .nil) (all_nil) (by decide +kernel)
def s61_10 : St := { ty := [T,X,T,L,L,L,X,X,X,L], pa := [(0,1),(1,2),(3,4),(5,6),(6,7),(7,8),(8,9)] }
theorem r61_10 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_10 :=
  .mk [] (.grow 0 (.red 4214915 (.grow 1 (.red 4247681 (.red 4247681 (.red 539021474 .nil))) .nil)) .nil) (all_nil) (by decide +kernel)
def s61_11 : St := { ty := [T,X,T,L,X,L,L,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(6,7),(7,8),(8,9)] }
theorem r61_11 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_11 :=
  .mk [] (.grow 0 (.red 4214915 (.grow 1 (.red 4247681 (.red 4247681 (.red 539021474 .nil))) .nil)) .nil) (all_nil) (by decide +kernel)
def s61_12 : St := { ty := [T,X,T,L,X,X,L,L,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(7,8),(8,9)] }
theorem r61_12 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_12 :=
  .mk [] (.grow 0 (.red 4214915 (.grow 1 (.red 4247681 (.red 4247681 (.red 539021474 .nil))) .nil)) .nil) (all_nil) (by decide +kernel)
def s61_13 : St := { ty := [T,X,T,L,X,X,X,L,L,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7),(8,9)] }
theorem r61_13 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_13 :=
  .mk [] (.grow 0 (.red 4214915 (.grow 1 (.red 4247681 (.red 4247681 (.red 539021474 .nil))) .nil)) .nil) (all_nil) (by decide +kernel)
def s61_14 : St := { ty := [T,X,L,T,L,L,X,X,X,L], pa := [(0,1),(1,2),(3,4),(5,6),(6,7),(7,8),(8,9)] }
theorem r61_14 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_14 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_15 : St := { ty := [T,X,L,T,X,L,L,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(6,7),(7,8),(8,9)] }
theorem r61_15 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_15 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_16 : St := { ty := [T,X,L,T,X,X,L,L,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(7,8),(8,9)] }
theorem r61_16 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_16 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_17 : St := { ty := [T,X,L,T,X,X,X,L,L,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7),(8,9)] }
theorem r61_17 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_17 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_18 : St := { ty := [T,X,X,T,L,L,L,X,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(6,7),(7,8),(8,9)] }
theorem r61_18 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_18 :=
  .mk [] (.grow 1 (.red 543182980 (.grow 1 (.red 4739329 (.red 543723649 .nil)) (.grow 1 (.red 543182980 (.red 69596627457 .nil)) (.grow 1 (.red 543182980 (.red 69596627457 .nil)) (.grow 1 (.red 543182980 (.red 69596627457 .nil)) (.grow 1 (.red 543182980 (.red 69596627457 .nil)) (.grow 0 (.red 4739329 (.red 69527437857 .nil)) .nil))))))) .nil) (all_nil) (by decide +kernel)
def s61_19 : St := { ty := [T,X,X,T,L,X,L,L,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(7,8),(8,9)] }
theorem r61_19 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_19 :=
  .mk [] (.grow 5 (.red 12669063 (.red 12701829 (.grow 5 (.red 12669063 (.red 12701829 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_20 : St := { ty := [T,X,X,T,L,X,X,L,L,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9)] }
theorem r61_20 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_20 :=
  .mk [] (.grow 1 (.red 543182980 (.grow 1 (.red 4739329 (.red 543723649 .nil)) (.grow 1 (.red 543182980 (.red 69596627457 .nil)) (.grow 1 (.red 543182980 (.red 69596627457 .nil)) (.grow 1 (.red 543182980 (.red 69596627457 .nil)) (.grow 1 (.red 543182980 (.red 69596627457 .nil)) (.grow 0 (.red 4739329 (.red 69527437857 .nil)) .nil))))))) .nil) (all_nil) (by decide +kernel)
def s61_21 : St := { ty := [T,X,X,L,T,L,L,X,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(6,7),(7,8),(8,9)] }
theorem r61_21 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_21 :=
  .mk [] (.grow 1 (.red 543182980 (.grow 1 (.red 4739329 (.red 4739332 (.red 543723649 .nil))) (.grow 2 (.red 809570433 (.red 103687930369 .nil)) (.grow 2 (.red 809570433 (.red 103687930369 .nil)) (.grow 2 (.red 809570433 (.red 103687930369 .nil)) (.red 543232129 (.grow 0 (.red 4739329 (.red 69527437857 .nil)) .nil))))))) .nil) (all_nil) (by decide +kernel)
def s61_22 : St := { ty := [T,X,X,L,T,X,L,L,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(7,8),(8,9)] }
theorem r61_22 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_22 :=
  .mk [] (.grow 5 (.red 12669063 (.red 12701829 (.grow 5 (.red 12669063 (.red 12701829 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_23 : St := { ty := [T,X,X,L,T,X,X,L,L,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9)] }
theorem r61_23 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_23 :=
  .mk [] (.grow 1 (.red 543182980 (.grow 1 (.red 4739329 (.red 4739332 (.red 543723649 .nil))) (.grow 2 (.red 809570433 (.red 103687930369 .nil)) (.grow 2 (.red 809570433 (.red 103687930369 .nil)) (.grow 2 (.red 809570433 (.red 103687930369 .nil)) (.red 543232129 (.grow 0 (.red 4739329 (.red 69527437857 .nil)) .nil))))))) .nil) (all_nil) (by decide +kernel)
def s61_24 : St := { ty := [T,X,X,X,T,L,L,L,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(7,8),(8,9)] }
theorem r61_24 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_24 :=
  .mk [] (.grow 8 (.red 19009674 (.red 19042440 (.grow 8 (.red 19009674 (.red 19042440 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_25 : St := { ty := [T,X,X,X,T,L,X,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7),(8,9)] }
theorem r61_25 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_25 :=
  .mk [] (.grow 6 (.red 14782600 (.red 14815366 (.grow 6 (.red 14782600 (.red 14815366 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_26 : St := { ty := [T,X,X,X,L,T,L,L,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(7,8),(8,9)] }
theorem r61_26 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_26 :=
  .mk [] (.grow 8 (.red 19009674 (.red 19042440 (.grow 8 (.red 19009674 (.red 19042440 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_27 : St := { ty := [T,X,X,X,L,T,X,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7),(8,9)] }
theorem r61_27 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_27 :=
  .mk [] (.grow 6 (.red 14782600 (.red 14815366 (.grow 6 (.red 14782600 (.red 14815366 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s61_28 : St := { ty := [T,X,X,X,X,T,L,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7),(8,9)] }
theorem r61_28 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_28 :=
  .mk [] (.grow 0 (.red 13263943254817 (.grow 5 (.red 17764794335393 (.red 17764794335393 (.red 2265166290981026 .nil))) .nil)) .nil) (all_nil) (by decide +kernel)
def s61_29 : St := { ty := [T,X,X,X,X,L,T,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7),(8,9)] }
theorem r61_29 : Refuted (types [10, 2, 4, 4, 1, 1, 0, 0]) 10 s61_29 :=
  .mk [] (.grow 1 (.red 13263943254817 (.red 13332126384262 (.red 180665499910 (.grow 1 (.red 543723649 (.red 1697784805740678 .nil)) (.grow 1 (.red 543723649 (.red 1697784805740678 .nil)) (.grow 1 (.red 543723649 (.red 1697784805740678 .nil)) (.grow 0 (.red 4739329 (.red 1706512110162082 .nil)) .nil))))))) .nil) (all_nil) (by decide +kernel)
theorem row61 : Row [10, 2, 4, 4, 1, 1, 0, 0] :=
  ⟨[s61_0,s61_1,s61_2,s61_3,s61_4,s61_5,s61_6,s61_7,s61_8,s61_9,s61_10,s61_11,s61_12,s61_13,s61_14,s61_15,s61_16,s61_17,s61_18,s61_19,s61_20,s61_21,s61_22,s61_23,s61_24,s61_25,s61_26,s61_27,s61_28,s61_29],by decide +kernel,(all_cons r61_0 (all_cons r61_1 (all_cons r61_2 (all_cons r61_3 (all_cons r61_4 (all_cons r61_5 (all_cons r61_6 (all_cons r61_7 (all_cons r61_8 (all_cons r61_9 (all_cons r61_10 (all_cons r61_11 (all_cons r61_12 (all_cons r61_13 (all_cons r61_14 (all_cons r61_15 (all_cons r61_16 (all_cons r61_17 (all_cons r61_18 (all_cons r61_19 (all_cons r61_20 (all_cons r61_21 (all_cons r61_22 (all_cons r61_23 (all_cons r61_24 (all_cons r61_25 (all_cons r61_26 (all_cons r61_27 (all_cons r61_28 (all_cons r61_29 all_nil))))))))))))))))))))))))))))))⟩
def s49_0 : St := { ty := [T,T,T,X,T], pa := [(0,1),(2,3),(3,4)] }
theorem r49_0 : Refuted (types [8, 4, 0, 1, 3, 2, 0, 1]) 8 s49_0 :=
  .mk [] (.grow 0 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246350557346 .nil)) (.grow 1 (.red 71880868 (.red 1246350557346 (.red 1246350557346 .nil))) .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 .nil)) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 (.red 1246082121891 .nil))) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) .nil))))) .nil))))))))) (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 5 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 .nil)))))))))))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 (.red 1246082121891 .nil))) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) .nil))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 .nil)) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) .nil)))) .nil))))))))) .nil)) .nil) (all_nil) (by decide +kernel)
def s49_1 : St := { ty := [T,X,T,T,T], pa := [(0,1),(1,2),(3,4)] }
theorem r49_1 : Refuted (types [8, 4, 0, 1, 3, 2, 0, 1]) 8 s49_1 :=
  .mk [] (.grow 3 (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246356849186 .nil)) (.grow 4 (.red 71880868 (.red 1246356849186 (.red 1246356849186 .nil))) .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 .nil)) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 (.red 1246088413731 .nil))) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) .nil))))) .nil))))))))) (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 5 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 .nil)))))))))))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 (.red 1246088413731 .nil))) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) .nil))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 .nil)) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) .nil)))) .nil))))))))) .nil)) .nil) (all_nil) (by decide +kernel)
theorem row49 : Row [8, 4, 0, 1, 3, 2, 0, 1] :=
  ⟨[s49_0,s49_1],by decide +kernel,(all_cons r49_0 (all_cons r49_1 all_nil))⟩
def s38_0 : St := { ty := [T,T], pa := [(0,1)] }
theorem r38_0 : Refuted (types [8, 2, 0, 0, 6, 6, 2, 2]) 8 s38_0 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 (.grow 2 (.site .A (.grow 4 (.grow 4 (.red 69783844 (.red 69783845 (.red 1134211678501 (.red 1134211678501 (.red 69783844 (.red 69783845 .nil)))))) (.grow 4 (.red 73961636 (.red 78723437057 (.red 8862585124 (.red 8862585124 (.red 73961636 (.red 78723437057 .nil)))))) (.grow 4 (.red 73961637 (.red 78721356289 (.red 8860504357 (.red 8860504357 (.red 73961637 (.red 78721356289 .nil)))))) (.grow 4 (.red 1168569319717 (.red 9131020452 (.red 9128939685 (.grow 5 (.red 1202929074470 (.red 9399455909 (.red 9397375142 (.red 1202929074470 (.red 9399455909 (.red 9397375142 (.red 1202929074470 (.red 9399455909 (.red 9397375142 .nil))))))))) (.red 1168569319717 (.red 9131020452 (.red 9128939685 .nil))))))) (.grow 4 (.red 1168569319717 (.red 9131020452 (.red 9128939685 (.grow 5 (.red 1202929074470 (.red 9399455909 (.red 9397375142 (.red 1202929074470 (.red 9399455909 (.red 9397375142 (.red 1202929074470 (.red 9399455909 (.red 9397375142 .nil))))))))) (.red 1168569319717 (.red 9131020452 (.red 9128939685 .nil))))))) (.grow 4 (.red 69783844 (.red 69783845 (.red 1134211678501 (.red 1134211678501 (.red 69783844 (.red 69783845 .nil)))))) (.grow 4 (.red 73961636 (.red 78723437057 (.red 8862585124 (.red 8862585124 (.red 73961636 (.red 78723437057 .nil)))))) (.grow 4 (.red 73961637 (.red 78721356289 (.red 8860504357 (.red 8860504357 (.red 73961637 (.red 78721356289 .nil)))))) .nil)))))))) .nil) (.red 69226882 (.red 69226882 (.grow 3 (.red 1245813719202 (.red 69243265 (.red 69243265 (.red 78452920705 (.grow 4 (.red 73961637 (.red 8860504485 (.red 8860504485 (.red 78721372673 (.red 8860504485 (.red 8860504485 (.red 78721372673 .nil))))))) (.red 69243265 (.red 69243265 (.red 78452920705 (.grow 4 (.red 78721372673 (.red 8860504485 (.red 8860504485 (.red 78721372673 .nil)))) .nil))))))))) (.grow 3 (.red 1211720335649 (.red 69767588 (.red 69243265 (.red 69243265 (.grow 5 (.red 73961636 (.red 8860504485 (.red 8860504485 (.red 78723437057 (.red 8862585124 (.red 8862585124 (.red 78723437057 .nil))))))) (.red 69767588 (.red 69243265 (.red 69243265 (.grow 4 (.red 73961636 (.red 1280710344865 (.red 8860504485 (.red 8860504485 (.red 73961636 (.red 1280710344865 .nil)))))) (.red 69767588 .nil)))))))))) (.red 69226882 (.red 69226882 (.grow 3 (.red 78452920705 (.grow 5 (.red 73961637 (.red 1246080090401 (.red 8860504357 (.red 8860504357 (.red 73961637 (.red 1246080090401 .nil)))))) (.red 69243265 (.red 69243265 (.red 78452920705 (.site .A (.grow 6 (.grow 6 (.red 1212324287142 (.red 1134211694886 (.red 1134211694886 .nil))) (.grow 6 (.red 1212326367910 (.red 8862585125 (.red 8862585125 .nil))) (.grow 6 (.red 1168569336102 (.red 9131020453 (.grow 7 (.red 1202929090855 (.red 9399455910 (.red 1202929090855 (.red 9399455910 .nil)))) .nil))) (.grow 6 (.red 1168569336102 (.red 9131020453 (.grow 7 (.red 1202929090855 (.red 9399455910 (.red 1202929090855 (.red 9399455910 .nil)))) .nil))) .nil)))) .nil) .nil)))))) (.grow 3 (.grow 5 (.red 78723437057 (.red 8862585124 (.red 8862585124 (.red 78723437057 .nil)))) (.red 69767588 (.red 69243265 (.red 69243265 (.site .A (.grow 6 (.grow 6 (.red 1245882913446 (.red 1134480113829 (.red 1134480113829 .nil))) (.grow 6 (.red 1246151332518 (.red 8860504358 (.red 8860504358 .nil))) (.grow 6 (.red 1168837755045 (.red 9128939686 (.grow 7 (.red 1203197509798 (.red 9397375143 (.red 1203197509798 (.red 9397375143 .nil)))) .nil))) (.grow 6 (.red 1168837755045 (.red 9128939686 (.grow 7 (.red 1203197509798 (.red 9397375143 (.red 1203197509798 (.red 9397375143 .nil)))) .nil))) .nil)))) .nil) (.red 69767588 .nil)))))) .nil))))))))) (.red 4755585 .nil))) .nil) .nil) (all_nil) (by decide +kernel)
theorem row38 : Row [8, 2, 0, 0, 6, 6, 2, 2] :=
  ⟨[s38_0],by decide +kernel,(all_cons r38_0 all_nil)⟩
def s50_0 : St := { ty := [T,T,T,X,T], pa := [(0,1),(2,3),(3,4)] }
theorem r50_0 : Refuted (types [8, 4, 0, 1, 3, 3, 1, 0]) 8 s50_0 :=
  .mk [] (.grow 0 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246350557346 (.red 1246350557346 .nil))) (.grow 1 (.red 71880868 (.red 1246350557346 .nil)) .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 (.red 1246082121891 .nil))) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) .nil))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 .nil)) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) .nil)))) .nil))))))))) (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 2 (.red 8441989 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 1080119585 (.red 138316137121 .nil)))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 (.red 1237561397505 .nil))) .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 .nil)) (.grow 1 (.red 4788353 (.red 1143269294370 (.red 1237559300481 .nil))) .nil)))) .nil))))))) .nil)) .nil) (all_nil) (by decide +kernel)
def s50_1 : St := { ty := [T,X,T,T,T], pa := [(0,1),(1,2),(3,4)] }
theorem r50_1 : Refuted (types [8, 4, 0, 1, 3, 3, 1, 0]) 8 s50_1 :=
  .mk [] (.grow 3 (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246356849186 (.red 1246356849186 .nil))) (.grow 4 (.red 71880868 (.red 1246356849186 .nil)) .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 (.red 1246088413731 .nil))) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) .nil))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 .nil)) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) .nil)))) .nil))))))))) (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 0 (.red 4214915 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 539021601 (.red 69059789217 .nil)))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 (.red 1238366703876 .nil))) .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 .nil)) (.grow 4 (.red 11079812 (.red 1143275586210 (.red 1238364606852 .nil))) .nil)))) .nil))))))) .nil)) .nil) (all_nil) (by decide +kernel)
theorem row50 : Row [8, 4, 0, 1, 3, 3, 1, 0] :=
  ⟨[s50_0,s50_1],by decide +kernel,(all_cons r50_0 (all_cons r50_1 all_nil))⟩
def s48_0 : St := { ty := [T,T,T,X,T], pa := [(0,1),(2,3),(3,4)] }
theorem r48_0 : Refuted (types [8, 4, 0, 1, 3, 1, 2, 0]) 8 s48_0 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1246082154657 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1211720335649 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1211451900194 .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1245813719202 .nil))) .nil)))))))) (.red 4755585 .nil))) (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 5 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 .nil)))))))))))))))))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 .nil)) .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 .nil)) (.grow 1 (.red 4788353 (.red 1143269294370 .nil)) .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 4788353 (.red 1143000858915 .nil)) .nil))) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 (.red 1246082121891 .nil)) (.grow 1 (.red 4788353 (.red 1143269294370 .nil)) .nil)))) .nil))))))))) .nil)) .nil) (all_nil) (by decide +kernel)
def s48_1 : St := { ty := [T,X,T,T,T], pa := [(0,1),(1,2),(3,4)] }
theorem r48_1 : Refuted (types [8, 4, 0, 1, 3, 1, 2, 0]) 8 s48_1 :=
  .mk [] (.grow 3 (.grow 4 (.red 11047044 (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1246088446497 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 69767588 (.red 1211726627489 .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1211458192034 .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.red 1245820011042 .nil))) .nil)))))))) (.red 11047044 .nil))) (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 5 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 .nil)))))))))))))))))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 .nil)) .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 .nil)) (.grow 4 (.red 11079812 (.red 1143275586210 .nil)) .nil)))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 11079812 (.red 1143007150755 .nil)) .nil))) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 (.red 1246088413731 .nil)) (.grow 4 (.red 11079812 (.red 1143275586210 .nil)) .nil)))) .nil))))))))) .nil)) .nil) (all_nil) (by decide +kernel)
theorem row48 : Row [8, 4, 0, 1, 3, 1, 2, 0] :=
  ⟨[s48_0,s48_1],by decide +kernel,(all_cons r48_0 (all_cons r48_1 all_nil))⟩
def s58_0 : St := { ty := [T,T,L,X,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6)] }
theorem r58_0 : Refuted (types [10, 2, 2, 3, 4, 0, 5, 0]) 10 s58_0 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 .nil) .nil) .nil) (all_nil) (by decide +kernel)
def s58_1 : St := { ty := [T,L,T,X,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6)] }
theorem r58_1 : Refuted (types [10, 2, 2, 3, 4, 0, 5, 0]) 10 s58_1 :=
  .mk [] (.grow 2 (.grow 3 (.red 8949891 (.red 1084772611 (.red 1084772611 (.red 8949891 (.grow 0 (.red 71323778 (.red 71323778 .nil)) (.red 207509537667 .nil)))))) (.grow 0 (.grow 3 (.red 172885135491 (.red 172885135491 (.red 172885135491 (.red 362685112504144163 (.red 172941738883 (.red 17765602182051 (.red 69226754 (.red 207509537667 .nil)))))))) .nil) (.grow 0 (.red 71323778 .nil) (.grow 0 (.red 71323778 .nil) (.red 173418234247 .nil))))) .nil) (all_nil) (by decide +kernel)
def s58_2 : St := { ty := [T,X,T,L,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6)] }
theorem r58_2 : Refuted (types [10, 2, 2, 3, 4, 0, 5, 0]) 10 s58_2 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s58_3 : St := { ty := [T,X,L,T,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6)] }
theorem r58_3 : Refuted (types [10, 2, 2, 3, 4, 0, 5, 0]) 10 s58_3 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s58_4 : St := { ty := [T,X,X,T,L,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6)] }
theorem r58_4 : Refuted (types [10, 2, 2, 3, 4, 0, 5, 0]) 10 s58_4 :=
  .mk [] (.grow 5 (.red 12669063 (.red 12701829 (.grow 5 (.red 12669063 (.red 12701829 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s58_5 : St := { ty := [T,X,X,L,T,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6)] }
theorem r58_5 : Refuted (types [10, 2, 2, 3, 4, 0, 5, 0]) 10 s58_5 :=
  .mk [] (.grow 5 (.red 12669063 (.red 12701829 (.grow 5 (.red 12669063 (.red 12701829 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s58_6 : St := { ty := [T,X,X,X,T,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6)] }
theorem r58_6 : Refuted (types [10, 2, 2, 3, 4, 0, 5, 0]) 10 s58_6 :=
  .mk [] (.grow 1 (.grow 1 (.red 4755585 (.red 543707393 (.red 543707393 (.red 4755585 (.grow 2 (.red 104157171845 (.red 809521569 (.red 1140237052957062 (.red 1698815331549857 (.red 809521569 (.red 606638465 (.red 8908307972259 (.red 149611165536646 .nil)))))))) (.grow 2 (.red 104157171845 (.red 809521569 (.red 1140237052957062 (.red 1698815331549857 (.red 809521569 (.red 606638465 (.red 8908307972259 (.red 149611165536646 .nil)))))))) .nil)))))) (.red 103624560769 (.grow 1 (.red 543723649 (.grow 0 (.red 8900248634017 (.red 104157692037 (.red 9999558398214 .nil))) .nil)) (.grow 1 (.red 543723649 (.grow 0 (.red 8900248634017 (.red 104157692037 (.red 9999558398214 .nil))) .nil)) (.grow 0 (.red 4739329 (.red 8900248634017 (.red 104157692037 (.grow 1 (.red 543707521 (.red 9930841018758 .nil)) (.grow 1 (.red 543707521 (.red 9930841018758 .nil)) .nil))))) (.grow 1 (.grow 2 (.red 104157171845 (.red 809521441 (.red 1140237321392390 (.red 1698849689191073 (.red 809521441 (.red 606654721 (.red 8908576407714 (.red 154009212047622 .nil)))))))) (.red 103624560769 .nil)) (.grow 1 (.grow 2 (.red 104157171845 (.red 809521441 (.red 1140237321392390 (.red 1698849689191073 (.red 809521441 (.red 606654721 (.red 8908576407714 (.red 154009212047622 .nil)))))))) (.red 103624560769 .nil)) .nil))))))) .nil) (all_nil) (by decide +kernel)
def s58_7 : St := { ty := [T,X,X,X,L,T,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6)] }
theorem r58_7 : Refuted (types [10, 2, 2, 3, 4, 0, 5, 0]) 10 s58_7 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 (.red 543707393 (.red 543707393 (.red 4755585 (.red 138248995457 (.grow 5 (.red 71405703 (.red 71405703 .nil)) .nil)))))) (.grow 5 (.grow 1 (.red 103624560769 (.red 103624560769 (.red 103624560769 (.red 103685358209 (.red 217443955275551011 (.red 8900248617635 (.red 138248995457 (.red 69308679 .nil)))))))) .nil) (.red 104157692037 (.grow 5 (.red 71405703 .nil) (.grow 5 (.red 71405703 .nil) .nil))))) .nil) (all_nil) (by decide +kernel)
theorem row58 : Row [10, 2, 2, 3, 4, 0, 5, 0] :=
  ⟨[s58_0,s58_1,s58_2,s58_3,s58_4,s58_5,s58_6,s58_7],by decide +kernel,(all_cons r58_0 (all_cons r58_1 (all_cons r58_2 (all_cons r58_3 (all_cons r58_4 (all_cons r58_5 (all_cons r58_6 (all_cons r58_7 all_nil))))))))⟩
def s12_0 : St := { ty := [], pa := [] }
theorem r12_0 : Refuted (types [6, 0, 0, 0, 6, 3, 6, 1]) 6 s12_0 :=
  .mk [] (.site .A (.grow 0 (.grow 0 (.grow 1 (.site .B (.grow 3 .nil .nil) (.grow 2 (.red 73961636 (.site .B (.grow 5 .nil .nil) .nil)) (.grow 2 (.site .B (.grow 5 .nil .nil) (.red 73994402 .nil)) .nil))) (.grow 1 (.grow 3 (.red 73961636 (.site .B (.grow 5 .nil .nil) .nil)) (.grow 3 (.site .B (.grow 5 .nil .nil) (.red 71897251 .nil)) (.site .A (.grow 4 (.grow 4 (.site .B (.grow 7 .nil .nil) (.red 69783845 .nil)) (.grow 4 (.site .B (.grow 7 .nil .nil) (.red 69800229 .nil)) (.grow 4 (.red 73961637 (.red 76058789 .nil)) .nil))) .nil) (.site .A (.grow 4 (.grow 4 (.site .B (.grow 7 .nil .nil) .nil) (.grow 4 (.site .B (.grow 7 .nil .nil) .nil) .nil)) .nil) .nil)))) .nil)) (.grow 0 (.grow 2 (.grow 3 (.site .B (.grow 5 .nil .nil) (.red 69783844 .nil)) (.grow 3 (.site .B (.grow 5 .nil .nil) (.red 71880868 .nil)) (.site .A (.grow 4 (.grow 4 (.red 69783844 (.site .B (.grow 7 .nil .nil) .nil)) (.grow 4 (.red 73961636 (.red 69800229 .nil)) (.grow 4 (.site .B (.grow 7 .nil .nil) (.red 76058789 .nil)) .nil))) .nil) (.site .A (.grow 4 (.grow 4 (.site .B (.grow 7 .nil .nil) .nil) (.grow 4 (.site .B (.grow 7 .nil .nil) .nil) .nil)) .nil) .nil)))) (.site .A (.grow 3 (.grow 3 (.grow 4 (.site .B (.grow 7 .nil .nil) .nil) (.grow 4 (.site .B (.grow 7 .nil .nil) .nil) .nil)) (.grow 3 (.grow 4 (.site .B (.grow 7 .nil .nil) (.red 69800357 .nil)) (.red 69783844 .nil)) (.grow 3 (.grow 4 (.site .B (.grow 7 .nil .nil) (.red 76075173 .nil)) (.red 73961636 .nil)) (.grow 3 (.grow 5 (.site .B (.grow 7 .nil .nil) (.red 69800229 .nil)) (.grow 5 (.site .B (.grow 7 .nil .nil) (.red 76058789 .nil)) (.site .A (.grow 6 (.grow 6 (.red 1280244748710 .nil) (.grow 6 (.red 1280513167782 .nil) .nil)) .nil) (.site .A (.grow 6 (.grow 6 (.red 1212594803238 .nil) (.grow 6 (.red 1212592722470 .nil) .nil)) .nil) .nil)))) (.grow 3 (.grow 5 (.site .B (.grow 7 .nil .nil) .nil) (.red 69783844 (.site .A (.grow 6 (.grow 6 (.red 1280242651686 .nil) (.grow 6 (.red 1280511070758 .nil) .nil)) .nil) (.red 69783844 .nil)))) (.grow 3 (.grow 5 (.site .B (.grow 7 .nil .nil) .nil) (.red 73961636 (.site .A (.grow 6 (.grow 6 (.red 1246954541478 .nil) (.grow 6 (.red 1246952460710 .nil) .nil)) .nil) (.red 73961636 .nil)))) .nil)))))) .nil) .nil)) .nil)) .nil) .nil) (all_nil) (by decide +kernel)
theorem row12 : Row [6, 0, 0, 0, 6, 3, 6, 1] :=
  ⟨[s12_0],by decide +kernel,(all_cons r12_0 all_nil)⟩
def s45_0 : St := { ty := [T,T,T,X,L], pa := [(0,1),(2,3),(3,4)] }
theorem r45_0 : Refuted (types [8, 3, 1, 1, 3, 0, 3, 0]) 8 s45_0 :=
  .mk [] (.grow 0 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 5 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 8867320195 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 (.red 69226882 (.red 69226882 (.red 1142997666 (.red 1143030178 .nil)))))))))))))) (.grow 1 (.red 4771969 (.red 4771969 .nil)) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71880868 .nil) .nil))) .nil))))))) .nil) .nil) (all_nil) (by decide +kernel)
def s45_1 : St := { ty := [T,L,T,X,T], pa := [(0,1),(2,3),(3,4)] }
theorem r45_1 : Refuted (types [8, 3, 1, 1, 3, 0, 3, 0]) 8 s45_1 :=
  .mk [] (.grow 3 (.red 8441989 (.red 8474755 (.grow 0 (.grow 5 (.red 8930246913 (.red 8930246913 (.red 69226754 (.red 69226754 (.red 8867336451 (.red 69226754 (.red 69226754 (.red 8867336451 (.red 69226754 (.red 69226754 (.red 1142997667 (.red 1143030179 (.red 69226754 (.red 69226754 (.red 1142997667 (.red 1143030179 .nil)))))))))))))))) (.grow 3 (.red 8441989 (.red 8474755 .nil)) (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 71897251 (.red 1142997668 (.red 1143030180 (.red 8932327681 (.red 8932327681 (.red 1211722383524 .nil)))))) .nil))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
def s45_2 : St := { ty := [T,X,T,T,L], pa := [(0,1),(1,2),(3,4)] }
theorem r45_2 : Refuted (types [8, 3, 1, 1, 3, 0, 3, 0]) 8 s45_2 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 3 (.grow 5 (.red 8863142145 (.red 69275909 (.red 69275909 (.red 8863142145 (.red 69275909 (.red 69275909 (.red 606093731 (.red 606126243 (.red 606093731 (.red 606126243 (.red 69275909 (.red 69275909 (.red 606093731 (.red 606126243 (.red 69275909 (.red 69275909 .nil)))))))))))))))) (.grow 1 (.red 4214915 (.red 4247681 .nil)) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71897251 (.red 606093732 (.red 606126244 (.red 606093730 (.red 606126242 (.red 1211728675364 .nil)))))) .nil))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
def s45_3 : St := { ty := [T,X,L,T,T], pa := [(0,1),(1,2),(3,4)] }
theorem r45_3 : Refuted (types [8, 3, 1, 1, 3, 0, 3, 0]) 8 s45_3 :=
  .mk [] (.grow 3 (.grow 1 (.red 4214915 (.red 4214915 (.red 4247681 (.red 4247681 (.grow 5 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 8863125889 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 (.red 606093730 (.red 606126242 (.red 69276037 (.red 69276037 .nil)))))))))))))) (.grow 1 (.red 4214915 (.red 4247681 .nil)) (.grow 1 (.red 4214915 (.red 4247681 (.grow 4 (.red 71880868 .nil) .nil))) .nil))))))) .nil) .nil) (all_nil) (by decide +kernel)
theorem row45 : Row [8, 3, 1, 1, 3, 0, 3, 0] :=
  ⟨[s45_0,s45_1,s45_2,s45_3],by decide +kernel,(all_cons r45_0 (all_cons r45_1 (all_cons r45_2 (all_cons r45_3 all_nil))))⟩
def s16_0 : St := { ty := [L,L,L,L,L,L], pa := [(0,1),(2,3),(4,5)] }
theorem r16_0 : Refuted (types [6, 0, 6, 0, 0, 0, 0, 0]) 6 s16_0 :=
  .mk [] (.grow 0 (.grow 0 (.red 9196028163 (.red 9196028163 (.red 9196028164 (.red 9196028164 (.red 9196028163 (.red 9196028163 .nil)))))) (.grow 0 (.red 9196028163 (.red 9196028163 (.red 9196028164 (.red 9196028164 (.red 9196028163 (.red 9196028163 .nil)))))) (.grow 0 (.red 9196028165 (.red 9196028165 (.red 9196028165 (.red 9196028165 (.red 9196028166 (.red 9196028166 .nil)))))) (.grow 0 (.red 9196028165 (.red 9196028165 (.red 9196028165 (.red 9196028165 (.red 9196028166 (.red 9196028166 .nil)))))) (.grow 0 (.red 8929689859 (.red 8929689859 (.red 8929689861 (.red 1177097912961 (.red 8929722881 (.red 8929722881 (.red 8929722881 (.red 8929722881 .nil)))))))) (.grow 0 (.red 8929689859 (.red 8929689859 (.red 8929689861 (.red 1177097912961 (.red 8929722881 (.red 8929722881 (.red 8929722881 (.red 8929722881 .nil)))))))) (.grow 0 (.red 8929689860 (.red 8929689860 (.red 8929689861 (.red 1143006610049 (.red 8929739137 (.red 8929739137 (.red 8929739137 (.red 8929739137 .nil)))))))) (.grow 0 (.red 8929689860 (.red 8929689860 (.red 8929689861 (.red 1143006610049 (.red 8929739137 (.red 8929739137 (.red 8929739137 (.red 8929739137 .nil)))))))) (.grow 0 (.red 8929689859 (.red 8929689861 (.red 8929689861 (.red 9196061185 (.red 9196061185 (.red 9196077441 (.red 9196077441 (.red 1177102139777 .nil)))))))) (.grow 0 (.red 8929689859 (.red 8929689861 (.red 8929689861 (.red 9196061185 (.red 9196061185 (.red 9196077441 (.red 9196077441 (.red 1177102139777 .nil)))))))) (.grow 0 (.red 8929689859 (.red 8929689862 (.red 8929689862 (.red 9196061185 (.red 9196061185 (.red 9196077441 (.red 9196077441 (.red 1143010836865 .nil)))))))) (.grow 0 (.red 8929689859 (.red 8929689862 (.red 8929689862 (.red 9196061185 (.red 9196061185 (.red 9196077441 (.red 9196077441 (.red 1143010836865 .nil)))))))) .nil)))))))))))) .nil) (all_nil) (by decide +kernel)
theorem row16 : Row [6, 0, 6, 0, 0, 0, 0, 0] :=
  ⟨[s16_0],by decide +kernel,(all_cons r16_0 all_nil)⟩
def s52_0 : St := { ty := [T,T,L,X,X,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7)] }
theorem r52_0 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_0 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 .nil) .nil) .nil) (all_nil) (by decide +kernel)
def s52_1 : St := { ty := [T,L,T,X,X,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7)] }
theorem r52_1 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_1 :=
  .mk [] (.grow 3 (.red 22129296852001 (.red 22197479948680 (.grow 3 (.red 1084788867 (.red 2832550061985928 .nil)) (.red 249389203976 (.grow 2 (.red 8933635 (.red 2841277370601634 .nil)) .nil))))) .nil) (all_nil) (by decide +kernel)
def s52_2 : St := { ty := [T,X,T,L,X,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7)] }
theorem r52_2 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_2 :=
  .mk [] (.grow 0 (.red 4214915 (.grow 1 (.red 4247681 (.red 4247681 (.red 539021474 .nil))) .nil)) .nil) (all_nil) (by decide +kernel)
def s52_3 : St := { ty := [T,X,L,T,X,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7)] }
theorem r52_3 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_3 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s52_4 : St := { ty := [T,X,X,T,L,X,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)] }
theorem r52_4 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_4 :=
  .mk [] (.grow 5 (.red 1625378952 (.grow 5 (.red 1170123277317 (.red 1625428101 (.red 1169856529057 .nil))) (.grow 5 (.red 13127941 (.red 1135763555333 (.red 13127944 (.red 1625854085 .nil)))) (.red 1625428101 (.grow 5 (.red 13127941 (.red 1135496790690 (.red 1625837829 (.red 13127944 .nil)))) .nil))))) .nil) (all_nil) (by decide +kernel)
def s52_5 : St := { ty := [T,X,X,L,T,X,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)] }
theorem r52_5 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_5 :=
  .mk [] (.grow 1 (.red 543182980 (.grow 1 (.red 4739329 (.red 4739332 (.red 543723649 .nil))) (.grow 2 (.red 809570433 (.red 103687930369 .nil)) (.red 543232129 (.grow 0 (.red 4739329 (.red 69527437857 .nil)) .nil))))) .nil) (all_nil) (by decide +kernel)
def s52_6 : St := { ty := [T,X,X,X,T,L,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7)] }
theorem r52_6 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_6 :=
  .mk [] (.grow 6 (.red 14782600 (.red 14815366 (.grow 6 (.red 14782600 (.red 14815366 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s52_7 : St := { ty := [T,X,X,X,L,T,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7)] }
theorem r52_7 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_7 :=
  .mk [] (.grow 6 (.red 14782600 (.red 14815366 (.grow 6 (.red 14782600 (.red 14815366 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
def s52_8 : St := { ty := [T,X,X,X,X,T,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7)] }
theorem r52_8 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_8 :=
  .mk [] (.grow 0 (.red 13263943254817 (.grow 5 (.red 17764794335393 (.red 17764794335393 (.red 2265166290981026 .nil))) .nil)) .nil) (all_nil) (by decide +kernel)
def s52_9 : St := { ty := [T,X,X,X,X,L,T,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7)] }
theorem r52_9 : Refuted (types [8, 2, 2, 4, 1, 1, 0, 0]) 8 s52_9 :=
  .mk [] (.grow 1 (.red 13263943254817 (.red 13332126384262 (.red 180665499910 (.grow 1 (.red 543723649 (.red 1697784805740678 .nil)) (.grow 0 (.red 4739329 (.red 1706512110162082 .nil)) .nil))))) .nil) (all_nil) (by decide +kernel)
theorem row52 : Row [8, 2, 2, 4, 1, 1, 0, 0] :=
  ⟨[s52_0,s52_1,s52_2,s52_3,s52_4,s52_5,s52_6,s52_7,s52_8,s52_9],by decide +kernel,(all_cons r52_0 (all_cons r52_1 (all_cons r52_2 (all_cons r52_3 (all_cons r52_4 (all_cons r52_5 (all_cons r52_6 (all_cons r52_7 (all_cons r52_8 (all_cons r52_9 all_nil))))))))))⟩
def s35_0 : St := { ty := [T,L,L,X,L], pa := [(0,1),(2,3),(3,4)] }
theorem r35_0 : Refuted (types [8, 1, 3, 1, 3, 3, 1, 1]) 8 s35_0 :=
  .mk [] (.grow 3 (.red 8441989 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.grow 1 (.red 1080119585 (.red 1080119713 (.grow 0 (.red 2402545718804739 (.red 2402545718804739 (.red 2402545718804866 (.red 2402579810107778 .nil)))) (.red 1084281121 (.red 1084281249 (.grow 0 (.red 2402545718804739 (.red 2402545718804739 (.red 2402545718804866 (.red 2402579810107778 .nil)))) (.grow 0 (.red 73994402 (.red 1177897419043 .nil)) (.red 1142997667 (.red 1143030179 (.grow 0 (.red 73994402 (.red 1177628983588 .nil)) (.red 1142997666 (.red 1143030178 (.grow 0 (.red 1143271358628 (.red 69243137 .nil)) (.grow 0 (.red 1143539794083 (.red 69243137 .nil)) (.grow 0 (.red 2401437886251138 (.red 2401437886251138 (.red 146572136611 (.red 146572136612 .nil)))) (.grow 0 (.red 2401506068856962 (.red 2401506068856962 (.red 146576298147 (.red 146576298148 .nil)))) (.grow 0 (.red 1143271358628 (.red 1134482199041 .nil)) (.grow 0 (.red 1143539794083 (.red 1134484296065 .nil)) .nil)))))))))))))))))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
def s35_1 : St := { ty := [T,X,L,L,L], pa := [(0,1),(1,2),(3,4)] }
theorem r35_1 : Refuted (types [8, 1, 3, 1, 3, 3, 1, 1]) 8 s35_1 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 606126242 (.red 606126243 (.red 539021729 (.red 539021729 (.red 539021601 (.red 539021729 .nil)))))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row35 : Row [8, 1, 3, 1, 3, 3, 1, 1] :=
  ⟨[s35_0,s35_1],by decide +kernel,(all_cons r35_0 (all_cons r35_1 all_nil))⟩
def s44_0 : St := { ty := [T,T,L,X,L], pa := [(0,1),(2,3),(3,4)] }
theorem r44_0 : Refuted (types [8, 2, 2, 1, 3, 4, 0, 1]) 8 s44_0 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 (.grow 3 (.red 8441989 (.red 8441989 (.red 8474755 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1246082154657 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 69767588 (.red 1211720335649 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1211451900194 (.red 78455001473 .nil)))) (.grow 3 (.red 8441989 (.red 8474755 (.red 1245813719202 (.red 78452920705 .nil)))) .nil)))))))) (.red 4755585 .nil))) .nil) .nil) (all_nil) (by decide +kernel)
def s44_1 : St := { ty := [T,L,T,X,L], pa := [(0,1),(2,3),(3,4)] }
theorem r44_1 : Refuted (types [8, 2, 2, 1, 3, 4, 0, 1]) 8 s44_1 :=
  .mk [] (.grow 3 (.red 8441989 (.red 8474755 (.grow 3 (.red 8441989 (.red 8474755 (.grow 2 (.red 1143030178 (.red 1143030179 (.red 1080119713 (.red 1080119713 (.red 1080119585 (.red 1080119713 .nil)))))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
def s44_2 : St := { ty := [T,X,T,L,L], pa := [(0,1),(1,2),(3,4)] }
theorem r44_2 : Refuted (types [8, 2, 2, 1, 3, 4, 0, 1]) 8 s44_2 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 4214915 (.red 539021601 (.grow 1 (.red 4247681 (.red 539021474 .nil)) (.red 539021601 .nil)))) .nil))) .nil) (all_nil) (by decide +kernel)
def s44_3 : St := { ty := [T,X,L,T,L], pa := [(0,1),(1,2),(3,4)] }
theorem r44_3 : Refuted (types [8, 2, 2, 1, 3, 4, 0, 1]) 8 s44_3 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 606126242 (.red 606126243 (.red 539021729 (.red 539021729 (.red 539021601 (.red 539021729 .nil)))))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row44 : Row [8, 2, 2, 1, 3, 4, 0, 1] :=
  ⟨[s44_0,s44_1,s44_2,s44_3],by decide +kernel,(all_cons r44_0 (all_cons r44_1 (all_cons r44_2 (all_cons r44_3 all_nil))))⟩
def s27_0 : St := { ty := [L,L,L,X,X,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7)] }
theorem r27_0 : Refuted (types [8, 0, 4, 4, 0, 0, 0, 0]) 8 s27_0 :=
  .mk [] (.grow 3 (.red 22129296852001 (.grow 3 (.red 1145131139 .nil) (.grow 3 (.red 1145131139 .nil) (.grow 3 (.red 1145131139 .nil) (.red 22197479948680 (.grow 3 (.red 1084788867 .nil) (.grow 3 (.red 1084788867 .nil) (.red 249389203976 .nil)))))))) .nil) (all_nil) (by decide +kernel)
def s27_1 : St := { ty := [L,X,L,L,X,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7)] }
theorem r27_1 : Refuted (types [8, 0, 4, 4, 0, 0, 0, 0]) 8 s27_1 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s27_2 : St := { ty := [L,X,X,L,L,X,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)] }
theorem r27_2 : Refuted (types [8, 0, 4, 4, 0, 0, 0, 0]) 8 s27_2 :=
  .mk [] (.grow 1 (.red 543182980 (.grow 1 (.red 1169041146369 (.red 543232129 .nil)) (.red 2379052996406297604 (.red 2379057394190664324 (.grow 1 (.red 4739329 (.red 1134681424385 (.red 606130433 (.red 606130433 (.red 4739332 .nil))))) (.grow 1 (.red 543182980 (.red 543232129 .nil)) (.grow 1 (.red 543182980 (.red 543232129 .nil)) (.red 543232129 .nil)))))))) .nil) (all_nil) (by decide +kernel)
def s27_3 : St := { ty := [L,X,X,X,L,L,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7)] }
theorem r27_3 : Refuted (types [8, 0, 4, 4, 0, 0, 0, 0]) 8 s27_3 :=
  .mk [] (.grow 6 (.red 14782600 (.red 14815366 .nil)) .nil) (all_nil) (by decide +kernel)
def s27_4 : St := { ty := [L,X,X,X,X,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7)] }
theorem r27_4 : Refuted (types [8, 0, 4, 4, 0, 0, 0, 0]) 8 s27_4 :=
  .mk [] (.grow 1 (.red 13263943254817 (.grow 1 (.red 608227457 .nil) (.grow 1 (.red 608227457 .nil) (.grow 1 (.red 608227457 .nil) (.red 13332126384262 (.red 180665499910 (.grow 1 (.red 543723649 .nil) (.grow 1 (.red 543723649 .nil) .nil)))))))) .nil) (all_nil) (by decide +kernel)
theorem row27 : Row [8, 0, 4, 4, 0, 0, 0, 0] :=
  ⟨[s27_0,s27_1,s27_2,s27_3,s27_4],by decide +kernel,(all_cons r27_0 (all_cons r27_1 (all_cons r27_2 (all_cons r27_3 (all_cons r27_4 all_nil)))))⟩
def s15_0 : St := { ty := [L,L,L,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5)] }
theorem r15_0 : Refuted (types [6, 0, 4, 2, 0, 0, 0, 0]) 6 s15_0 :=
  .mk [] (.grow 0 (.grow 0 (.red 1411449603 (.red 1143030531 .nil)) (.grow 0 (.red 71323778 (.red 9196028163 (.red 71323778 .nil))) (.grow 0 (.red 71323778 (.red 71323778 (.red 9196028166 .nil))) (.grow 0 (.red 69226754 (.red 69226754 (.red 69763457 .nil))) (.red 1411449603 (.grow 0 (.red 69226754 (.red 69226754 (.red 69763841 .nil))) (.red 1143030531 .nil))))))) .nil) (all_nil) (by decide +kernel)
def s15_1 : St := { ty := [L,X,L,L,X,L], pa := [(0,1),(1,2),(3,4),(4,5)] }
theorem r15_1 : Refuted (types [6, 0, 4, 2, 0, 0, 0, 0]) 6 s15_1 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s15_2 : St := { ty := [L,X,X,L,L,L], pa := [(0,1),(1,2),(2,3),(4,5)] }
theorem r15_2 : Refuted (types [6, 0, 4, 2, 0, 0, 0, 0]) 6 s15_2 :=
  .mk [] (.grow 4 (.grow 4 (.red 69763713 (.red 69763713 (.red 69292294 .nil))) (.red 874545665 (.grow 4 (.red 69763716 (.red 69292294 (.red 69763716 .nil))) (.red 606126593 (.grow 4 (.red 874545665 (.red 606126593 .nil)) (.grow 4 (.red 71844481 (.red 874545665 (.red 71389318 .nil))) (.grow 4 (.red 71389318 (.red 71844484 (.red 606126593 .nil))) .nil))))))) .nil) (all_nil) (by decide +kernel)
theorem row15 : Row [6, 0, 4, 2, 0, 0, 0, 0] :=
  ⟨[s15_0,s15_1,s15_2],by decide +kernel,(all_cons r15_0 (all_cons r15_1 (all_cons r15_2 all_nil)))⟩
def s57_0 : St := { ty := [T,L,L,L,L,X,X,X,X,L], pa := [(0,1),(2,3),(4,5),(5,6),(6,7),(7,8),(8,9)] }
theorem r57_0 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_0 :=
  .mk [] (.grow 0 .nil .nil) (all_nil) (by decide +kernel)
def s57_1 : St := { ty := [T,L,L,X,L,L,X,X,X,L], pa := [(0,1),(2,3),(3,4),(5,6),(6,7),(7,8),(8,9)] }
theorem r57_1 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_1 :=
  .mk [] (.grow 0 .nil .nil) (all_nil) (by decide +kernel)
def s57_2 : St := { ty := [T,L,L,X,X,L,L,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(6,7),(7,8),(8,9)] }
theorem r57_2 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_2 :=
  .mk [] (.grow 0 .nil .nil) (all_nil) (by decide +kernel)
def s57_3 : St := { ty := [T,L,L,X,X,X,L,L,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(7,8),(8,9)] }
theorem r57_3 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_3 :=
  .mk [] (.grow 0 .nil .nil) (all_nil) (by decide +kernel)
def s57_4 : St := { ty := [T,L,L,X,X,X,X,L,L,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7),(8,9)] }
theorem r57_4 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_4 :=
  .mk [] (.grow 0 .nil .nil) (all_nil) (by decide +kernel)
def s57_5 : St := { ty := [T,X,L,L,L,L,X,X,X,L], pa := [(0,1),(1,2),(3,4),(5,6),(6,7),(7,8),(8,9)] }
theorem r57_5 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_5 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s57_6 : St := { ty := [T,X,L,L,X,L,L,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(6,7),(7,8),(8,9)] }
theorem r57_6 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_6 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s57_7 : St := { ty := [T,X,L,L,X,X,L,L,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(7,8),(8,9)] }
theorem r57_7 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_7 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s57_8 : St := { ty := [T,X,L,L,X,X,X,L,L,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7),(8,9)] }
theorem r57_8 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_8 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s57_9 : St := { ty := [T,X,X,L,L,L,L,X,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(6,7),(7,8),(8,9)] }
theorem r57_9 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_9 :=
  .mk [] (.grow 0 (.red 543182980 .nil) .nil) (all_nil) (by decide +kernel)
def s57_10 : St := { ty := [T,X,X,L,L,X,L,L,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(7,8),(8,9)] }
theorem r57_10 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_10 :=
  .mk [] (.grow 0 (.red 543182980 .nil) .nil) (all_nil) (by decide +kernel)
def s57_11 : St := { ty := [T,X,X,L,L,X,X,L,L,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9)] }
theorem r57_11 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_11 :=
  .mk [] (.grow 0 (.red 543182980 .nil) .nil) (all_nil) (by decide +kernel)
def s57_12 : St := { ty := [T,X,X,X,L,L,L,L,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(7,8),(8,9)] }
theorem r57_12 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_12 :=
  .mk [] (.grow 8 (.red 19009674 (.red 19042440 .nil)) .nil) (all_nil) (by decide +kernel)
def s57_13 : St := { ty := [T,X,X,X,L,L,X,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7),(8,9)] }
theorem r57_13 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_13 :=
  .mk [] (.grow 6 (.red 14782600 (.red 14815366 .nil)) .nil) (all_nil) (by decide +kernel)
def s57_14 : St := { ty := [T,X,X,X,X,L,L,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7),(8,9)] }
theorem r57_14 : Refuted (types [10, 1, 5, 4, 1, 0, 1, 0]) 10 s57_14 :=
  .mk [] (.grow 0 (.red 13263943254817 .nil) .nil) (all_nil) (by decide +kernel)
theorem row57 : Row [10, 1, 5, 4, 1, 0, 1, 0] :=
  ⟨[s57_0,s57_1,s57_2,s57_3,s57_4,s57_5,s57_6,s57_7,s57_8,s57_9,s57_10,s57_11,s57_12,s57_13,s57_14],by decide +kernel,(all_cons r57_0 (all_cons r57_1 (all_cons r57_2 (all_cons r57_3 (all_cons r57_4 (all_cons r57_5 (all_cons r57_6 (all_cons r57_7 (all_cons r57_8 (all_cons r57_9 (all_cons r57_10 (all_cons r57_11 (all_cons r57_12 (all_cons r57_13 (all_cons r57_14 all_nil)))))))))))))))⟩
def s56_0 : St := { ty := [T,L,L,L,X,X,X,X,X,X], pa := [(0,1),(2,3),(4,5),(4,6),(5,7),(6,8),(7,9),(8,9)] }
theorem r56_0 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_0 :=
  .mk [] (.red 208591242501 .nil) (all_nil) (by decide +kernel)
def s56_1 : St := { ty := [T,L,L,X,L,X,X,X,X,X], pa := [(0,1),(2,3),(3,4),(5,6),(5,7),(6,8),(7,9),(8,9)] }
theorem r56_1 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_1 :=
  .mk [] (.grow 0 .nil .nil) (all_nil) (by decide +kernel)
def s56_2 : St := { ty := [T,L,L,X,X,X,X,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9)] }
theorem r56_2 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_2 :=
  .mk [] (.grow 0 .nil .nil) (all_nil) (by decide +kernel)
def s56_3 : St := { ty := [T,X,L,L,L,X,X,X,X,X], pa := [(0,1),(1,2),(3,4),(5,6),(5,7),(6,8),(7,9),(8,9)] }
theorem r56_3 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_3 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s56_4 : St := { ty := [T,X,L,L,X,X,X,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9)] }
theorem r56_4 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_4 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s56_5 : St := { ty := [T,X,X,L,L,X,X,X,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(7,8),(8,9)] }
theorem r56_5 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_5 :=
  .mk [] (.grow 0 (.red 543182980 .nil) .nil) (all_nil) (by decide +kernel)
def s56_6 : St := { ty := [T,X,X,X,L,L,X,X,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7),(7,8),(8,9)] }
theorem r56_6 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_6 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 (.red 543707393 (.red 543707393 (.red 543707393 .nil)))) .nil) .nil) (all_nil) (by decide +kernel)
def s56_7 : St := { ty := [T,X,X,X,X,L,L,X,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7),(7,8),(8,9)] }
theorem r56_7 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_7 :=
  .mk [] (.grow 0 (.red 13263943254817 .nil) .nil) (all_nil) (by decide +kernel)
def s56_8 : St := { ty := [T,X,X,X,X,X,L,L,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(7,8),(8,9)] }
theorem r56_8 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_8 :=
  .mk [] (.grow 0 (.red 2265166301381537 .nil) .nil) (all_nil) (by decide +kernel)
def s56_9 : St := { ty := [T,X,X,X,X,X,X,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(8,9)] }
theorem r56_9 : Refuted (types [10, 1, 3, 6, 1, 0, 1, 0]) 10 s56_9 :=
  .mk [] (.grow 0 (.grow 1 (.red 4755585 (.red 543707393 (.red 543707393 (.red 543707393 .nil)))) .nil) .nil) (all_nil) (by decide +kernel)
theorem row56 : Row [10, 1, 3, 6, 1, 0, 1, 0] :=
  ⟨[s56_0,s56_1,s56_2,s56_3,s56_4,s56_5,s56_6,s56_7,s56_8,s56_9],by decide +kernel,(all_cons r56_0 (all_cons r56_1 (all_cons r56_2 (all_cons r56_3 (all_cons r56_4 (all_cons r56_5 (all_cons r56_6 (all_cons r56_7 (all_cons r56_8 (all_cons r56_9 all_nil))))))))))⟩
def s41_0 : St := { ty := [T,X,X,X,T], pa := [(0,1),(1,2),(2,3),(3,4)] }
theorem r41_0 : Refuted (types [8, 2, 0, 3, 3, 4, 0, 1]) 8 s41_0 :=
  .mk [] (.grow 2 (.red 103624560769 (.red 104157171845 (.grow 0 (.grow 1 (.red 4755585 (.red 4755585 (.red 4755585 (.red 4755585 .nil)))) (.red 809521314 (.red 13332117999877 (.grow 1 (.red 810045825 (.red 810045825 (.red 13264002044289 (.red 69594009891 (.red 8900248617634 (.red 69594009891 (.grow 1 (.red 810045953 (.red 606634147 (.red 606634147 (.red 606634147 (.red 69594550785 .nil))))) (.red 8900248617634 (.red 13264002044289 .nil))))))))) (.red 13332117999877 .nil))))) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row41 : Row [8, 2, 0, 3, 3, 4, 0, 1] :=
  ⟨[s41_0],by decide +kernel,(all_cons r41_0 all_nil)⟩
def s32_0 : St := { ty := [T,X,X,X,L], pa := [(0,1),(1,2),(2,3),(3,4)] }
theorem r32_0 : Refuted (types [8, 1, 1, 3, 3, 2, 3, 0]) 8 s32_0 :=
  .mk [] (.grow 3 (.red 104157171845 (.grow 3 (.red 8949893 (.red 8949893 .nil)) (.grow 2 (.red 103624560769 (.red 103624560769 (.red 103685358209 (.red 1080578309 (.red 103624560769 (.red 1080119458 (.red 13332186681477 (.grow 3 (.red 1080578437 (.red 8933765 (.red 8933765 (.red 138314043653 .nil)))) (.red 13332186681477 .nil))))))))) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row32 : Row [8, 1, 1, 3, 3, 2, 3, 0] :=
  ⟨[s32_0],by decide +kernel,(all_cons r32_0 all_nil)⟩
def s6_0 : St := { ty := [L,X,L], pa := [(0,1),(1,2)] }
theorem r6_0 : Refuted (types [6, 0, 2, 1, 2, 2, 2, 0]) 6 s6_0 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 606126242 (.red 606126243 (.red 539021729 (.red 606654721 (.red 539021729 (.red 606638465 (.red 539021601 (.red 539021729 .nil)))))))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row6 : Row [6, 0, 2, 1, 2, 2, 2, 0] :=
  ⟨[s6_0],by decide +kernel,(all_cons r6_0 all_nil)⟩
def s25_0 : St := { ty := [L,X,X,X,L], pa := [(0,1),(1,2),(2,3),(3,4)] }
theorem r25_0 : Refuted (types [8, 0, 2, 3, 3, 1, 4, 0]) 8 s25_0 :=
  .mk [] (.grow 1 (.grow 1 (.red 4755585 (.red 543707393 (.red 4755585 .nil))) (.red 1134680932993 (.red 103624560769 (.red 103685358209 (.grow 1 (.red 4739329 (.red 1134680932993 (.red 543707393 (.red 103685358209 .nil)))) .nil))))) .nil) (all_nil) (by decide +kernel)
theorem row25 : Row [8, 0, 2, 3, 3, 1, 4, 0] :=
  ⟨[s25_0],by decide +kernel,(all_cons r25_0 all_nil)⟩
def s8_0 : St := { ty := [T,X,L], pa := [(0,1),(1,2)] }
theorem r8_0 : Refuted (types [6, 1, 1, 1, 2, 3, 1, 0]) 6 s8_0 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 606126242 (.red 606126243 (.red 539021729 (.red 539021729 (.red 539021601 (.red 539021729 .nil)))))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row8 : Row [6, 1, 1, 1, 2, 3, 1, 0] :=
  ⟨[s8_0],by decide +kernel,(all_cons r8_0 all_nil)⟩
def s51_0 : St := { ty := [T,L,L,X,X,X,X,L], pa := [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7)] }
theorem r51_0 : Refuted (types [8, 1, 3, 4, 1, 0, 1, 0]) 8 s51_0 :=
  .mk [] (.grow 0 .nil .nil) (all_nil) (by decide +kernel)
def s51_1 : St := { ty := [T,X,L,L,X,X,X,L], pa := [(0,1),(1,2),(3,4),(4,5),(5,6),(6,7)] }
theorem r51_1 : Refuted (types [8, 1, 3, 4, 1, 0, 1, 0]) 8 s51_1 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil) (all_nil) (by decide +kernel)
def s51_2 : St := { ty := [T,X,X,L,L,X,X,L], pa := [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)] }
theorem r51_2 : Refuted (types [8, 1, 3, 4, 1, 0, 1, 0]) 8 s51_2 :=
  .mk [] (.grow 0 (.red 543182980 .nil) .nil) (all_nil) (by decide +kernel)
def s51_3 : St := { ty := [T,X,X,X,L,L,X,L], pa := [(0,1),(1,2),(2,3),(3,4),(5,6),(6,7)] }
theorem r51_3 : Refuted (types [8, 1, 3, 4, 1, 0, 1, 0]) 8 s51_3 :=
  .mk [] (.grow 6 (.red 14782600 (.red 14815366 .nil)) .nil) (all_nil) (by decide +kernel)
def s51_4 : St := { ty := [T,X,X,X,X,L,L,L], pa := [(0,1),(1,2),(2,3),(3,4),(4,5),(6,7)] }
theorem r51_4 : Refuted (types [8, 1, 3, 4, 1, 0, 1, 0]) 8 s51_4 :=
  .mk [] (.grow 0 (.red 13263943254817 .nil) .nil) (all_nil) (by decide +kernel)
theorem row51 : Row [8, 1, 3, 4, 1, 0, 1, 0] :=
  ⟨[s51_0,s51_1,s51_2,s51_3,s51_4],by decide +kernel,(all_cons r51_0 (all_cons r51_1 (all_cons r51_2 (all_cons r51_3 (all_cons r51_4 all_nil)))))⟩
def s9_0 : St := { ty := [T,X,T], pa := [(0,1),(1,2)] }
theorem r9_0 : Refuted (types [6, 2, 0, 1, 2, 0, 2, 0]) 6 s9_0 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 (.grow 0 (.red 539021729 (.red 606654721 (.red 539021729 (.red 606638465 .nil)))) .nil))) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row9 : Row [6, 2, 0, 1, 2, 0, 2, 0] :=
  ⟨[s9_0],by decide +kernel,(all_cons r9_0 all_nil)⟩
def s31_0 : St := { ty := [T,X,X,X,L], pa := [(0,1),(1,2),(2,3),(3,4)] }
theorem r31_0 : Refuted (types [8, 1, 1, 3, 3, 0, 4, 0]) 8 s31_0 :=
  .mk [] (.grow 3 (.red 104157171845 (.grow 3 (.red 8949893 (.red 8949893 .nil)) (.grow 3 (.red 1080578309 (.red 8933637 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row31 : Row [8, 1, 1, 3, 3, 0, 4, 0] :=
  ⟨[s31_0],by decide +kernel,(all_cons r31_0 all_nil)⟩
def s17_0 : St := { ty := [T,X,L], pa := [(0,1),(1,2)] }
theorem r17_0 : Refuted (types [6, 1, 1, 1, 3, 0, 4, 0]) 6 s17_0 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row17 : Row [6, 1, 1, 1, 3, 0, 4, 0] :=
  ⟨[s17_0],by decide +kernel,(all_cons r17_0 all_nil)⟩
def s5_0 : St := { ty := [L,X,L], pa := [(0,1),(1,2)] }
theorem r5_0 : Refuted (types [6, 0, 2, 1, 2, 0, 3, 0]) 6 s5_0 :=
  .mk [] (.grow 1 (.red 4214915 (.red 4247681 (.grow 1 (.red 4214915 (.red 4247681 .nil)) .nil))) .nil) (all_nil) (by decide +kernel)
theorem row5 : Row [6, 0, 2, 1, 2, 0, 3, 0] :=
  ⟨[s5_0],by decide +kernel,(all_cons r5_0 all_nil)⟩
def s13_0 : St := { ty := [X,X,X,X,X,X], pa := [(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)] }
theorem r13_0 : Refuted (types [6, 0, 0, 6, 0, 0, 0, 0]) 6 s13_0 :=
  .mk [] (.red 70070092545 .nil) (all_nil) (by decide +kernel)
theorem row13 : Row [6, 0, 0, 6, 0, 0, 0, 0] :=
  ⟨[s13_0],by decide +kernel,(all_cons r13_0 all_nil)⟩
theorem row3 : Row [6, 0, 0, 3, 2, 0, 3, 0] :=
  ⟨[],by decide +kernel,all_nil⟩

end SubcubicPacking.Search
