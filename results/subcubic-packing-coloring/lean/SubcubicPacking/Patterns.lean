-- The reducible patterns, each checked by its polynomial.
import PackingSearch

namespace SubcubicPacking.Search
set_option maxRecDepth 100000

def patterns : Tree := (.node (.node (.node (.node (.node (.node (.node (.node .leaf 1240
  [(false,[false,true,true]),(false,[true,true]),(false,[false]),(false,[])]
  .leaf) 1242
  [(false,[false,true,true]),(false,[true,true]),(false,[true]),(false,[])]
  (.node .leaf 1243
  [(false,[false,true,true]),(false,[true,true]),(false,[true]),(true,[])]
  .leaf)) 36191
  [(false,[false,false,true,true]),(false,[true,false,true]),(false,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 36313
  [(false,[false,false,true,true]),(false,[true,true,true]),(false,[true,true]),(false,[false]),(true,[])]
  .leaf) 40431
  [(false,[false,true,true,true]),(false,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)) 40923
  [(false,[false,true,true,true]),(true,[true,true,true]),(false,[true,true]),(false,[true]),(true,[])]
  (.node (.node (.node .leaf 40927
  [(false,[false,true,true,true]),(true,[true,true,true]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf) 42399
  [(false,[true,false,false,true]),(false,[true,true,false]),(false,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 43099
  [(false,[true,false,true,false]),(false,[false,false,true]),(false,[true,true]),(false,[true]),(true,[])]
  .leaf)) 44415
  [(false,[true,false,true,true]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 2198871
  [(false,[false,false,false,true,true]),(false,[false,false,true,true]),(false,[true,false,true]),(false,[true,false]),(true,[true]),(true,[])]
  .leaf) 2198911
  [(false,[false,false,false,true,true]),(false,[false,false,true,true]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf))) 2200960
  [(false,[false,false,false,true,true]),(false,[false,true,false,true]),(false,[true,true,false]),(false,[false,false]),(false,[false]),(false,[])]
  (.node (.node (.node (.node .leaf 2200962
  [(false,[false,false,false,true,true]),(false,[false,true,false,true]),(false,[true,true,false]),(false,[false,false]),(false,[true]),(false,[])]
  .leaf) 2201087
  [(false,[false,false,false,true,true]),(false,[false,true,false,true]),(false,[true,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 2201935
  [(false,[false,false,false,true,true]),(false,[false,true,true,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  .leaf)) 2203135
  [(false,[false,false,false,true,true]),(false,[false,true,true,true]),(false,[true,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 2205055
  [(false,[false,false,false,true,true]),(false,[true,false,false,true]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 2209791
  [(false,[false,false,false,true,true]),(false,[true,true,false,true]),(true,[true,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 2210127
  [(false,[false,false,false,true,true]),(false,[true,true,true,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 2226079
  [(false,[false,false,false,true,true]),(true,[true,true,false,true]),(true,[true,true,false]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf) 2264533
  [(false,[false,false,true,false,true]),(false,[false,false,true,true]),(false,[true,true,true]),(false,[true,false]),(true,[false]),(true,[])]
  (.node .leaf 2264567
  [(false,[false,false,true,false,true]),(false,[false,false,true,true]),(false,[true,true,true]),(true,[true,false]),(true,[true]),(true,[])]
  .leaf)) 2271453
  [(false,[false,false,true,false,true]),(false,[true,false,true,false]),(false,[false,true,true]),(false,[true,true]),(true,[false]),(true,[])]
  (.node (.node .leaf 2272508
  [(false,[false,false,true,false,true]),(false,[true,false,true,true]),(false,[false,true,true]),(true,[true,true]),(true,[false]),(false,[])]
  .leaf) 2275567
  [(false,[false,false,true,false,true]),(false,[true,true,true,false]),(false,[false,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)))) 2297033
  [(false,[false,false,true,true,false]),(false,[false,false,true,true]),(false,[false,true,true]),(false,[false,true]),(false,[false]),(true,[])]
  (.node (.node (.node (.node (.node .leaf 2305390
  [(false,[false,false,true,true,false]),(false,[true,false,true,true]),(false,[true,false,true]),(true,[false,true]),(true,[true]),(false,[])]
  .leaf) 2305919
  [(false,[false,false,true,true,false]),(false,[true,false,true,true]),(true,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 2306255
  [(false,[false,false,true,true,false]),(false,[true,true,false,false]),(false,[false,true,true]),(false,[false,true]),(true,[true]),(true,[])]
  .leaf)) 2334207
  [(false,[false,false,true,true,true]),(false,[false,true,true,true]),(false,[true,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 2338165
  [(false,[false,false,true,true,true]),(false,[true,false,true,true]),(false,[true,false,true]),(true,[true,false]),(true,[false]),(true,[])]
  .leaf) 2338679
  [(false,[false,false,true,true,true]),(false,[true,false,true,true]),(true,[true,false,true]),(true,[true,false]),(true,[true]),(true,[])]
  .leaf)) 2338813
  [(false,[false,false,true,true,true]),(false,[true,false,true,true]),(true,[true,true,true]),(true,[true,true]),(true,[false]),(true,[])]
  (.node (.node (.node .leaf 2338815
  [(false,[false,false,true,true,true]),(false,[true,false,true,true]),(true,[true,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 2358255
  [(false,[false,false,true,true,true]),(true,[true,true,true,false]),(true,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 2398971
  [(false,[false,true,false,false,true]),(false,[false,true,true,false]),(true,[false,true,true]),(true,[true,true]),(false,[true]),(true,[])]
  .leaf)) 2400159
  [(false,[false,true,false,false,true]),(false,[false,true,true,true]),(true,[true,true,false]),(false,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 2428171
  [(false,[false,true,false,true,false]),(false,[false,false,true,true]),(false,[true,false,false]),(false,[false,true]),(false,[true]),(true,[])]
  .leaf) 2471615
  [(false,[false,true,false,true,true]),(false,[true,true,false,true]),(true,[false,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf))) 2493535
  [(false,[false,true,true,false,false]),(false,[false,false,true,true]),(false,[false,false,true]),(false,[true,true]),(true,[true]),(true,[])]
  (.node (.node (.node (.node .leaf 2531071
  [(false,[false,true,true,false,true]),(false,[false,true,true,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 2656607
  [(false,[true,false,false,false,true]),(false,[false,false,true,false]),(false,[true,false,true]),(false,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 2657789
  [(false,[true,false,false,false,true]),(false,[false,false,true,true]),(false,[true,true,true]),(true,[true,true]),(true,[false]),(true,[])]
  .leaf)) 2756079
  [(false,[true,false,true,false,false]),(false,[false,false,true,true]),(false,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 2969467
  [(false,[true,true,false,true,false]),(true,[false,false,true,true]),(true,[true,false,true]),(true,[true,true]),(false,[true]),(true,[])]
  .leaf) 3669757
  [(true,[false,true,true,true,true]),(true,[true,true,true,true]),(true,[false,true,true]),(true,[true,true]),(true,[false]),(true,[])]
  .leaf)) 274837839
  [(false,[false,false,false,false,true,true]),(false,[false,false,false,true,true]),(false,[true,true,false,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 274900735
  [(false,[false,false,false,false,true,true]),(false,[false,false,true,false,true]),(false,[true,false,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 274919295
  [(false,[false,false,false,false,true,true]),(false,[false,false,true,false,true]),(true,[true,false,true,true]),(true,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 274987887
  [(false,[false,false,false,false,true,true]),(false,[false,false,true,true,true]),(true,[true,true,true,false]),(true,[true,false,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 275027135
  [(false,[false,false,false,false,true,true]),(false,[false,true,false,false,true]),(false,[false,true,false,true]),(false,[false,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 275132031
  [(false,[false,false,false,false,true,true]),(false,[false,true,true,false,false]),(false,[true,false,true,true]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf))))) 275288575
  [(false,[false,false,false,false,true,true]),(false,[true,false,false,false,true]),(false,[false,true,false,false]),(false,[true,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node (.node (.node (.node (.node .leaf 275292543
  [(false,[false,false,false,false,true,true]),(false,[true,false,false,false,true]),(false,[true,false,false,false]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 275329359
  [(false,[false,false,false,false,true,true]),(false,[true,false,false,true,false]),(false,[true,true,false,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 275514655
  [(false,[false,false,false,false,true,true]),(false,[true,true,false,false,false]),(false,[false,false,false,true]),(false,[true,false,false]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf)) 275670975
  [(false,[false,false,false,false,true,true]),(false,[true,true,true,false,false]),(true,[true,false,false,true]),(true,[true,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 279031727
  [(false,[false,false,false,true,false,true]),(false,[false,false,false,true,true]),(false,[true,false,true,true]),(true,[true,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 279127231
  [(false,[false,false,false,true,false,true]),(false,[false,false,true,true,false]),(false,[true,false,false,true]),(false,[false,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 279130095
  [(false,[false,false,false,true,false,true]),(false,[false,false,true,true,false]),(false,[true,false,true,true]),(true,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 279226525
  [(false,[false,false,false,true,false,true]),(false,[false,true,false,false,true]),(false,[true,false,true,false]),(false,[false,true,false]),(false,[true,true]),(true,[false]),(true,[])]
  .leaf) 279312127
  [(false,[false,false,false,true,false,true]),(false,[false,true,false,true,true]),(true,[true,true,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 279554991
  [(false,[false,false,false,true,false,true]),(false,[true,false,false,true,true]),(false,[true,false,true,false]),(true,[true,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)) 279714031
  [(false,[false,false,false,true,false,true]),(false,[true,true,false,false,false]),(false,[false,true,true,false]),(false,[false,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 281185519
  [(false,[false,false,false,true,true,false]),(false,[false,false,true,false,true]),(false,[false,false,true,true]),(false,[false,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 281322527
  [(false,[false,false,false,true,true,false]),(false,[false,true,false,false,true]),(false,[true,false,false,true]),(false,[false,false,false]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf))) 281617791
  [(false,[false,false,false,true,true,false]),(false,[true,false,false,true,false]),(false,[true,false,false,true]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node (.node (.node .leaf 281814107
  [(false,[false,false,false,true,true,false]),(false,[true,true,false,false,false]),(false,[true,false,false,true]),(false,[false,false,true]),(false,[true,true]),(false,[true]),(true,[])]
  .leaf) 281843439
  [(false,[false,false,false,true,true,false]),(false,[true,true,false,false,true]),(false,[false,true,false,true]),(true,[false,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 287423295
  [(false,[false,false,true,false,false,true]),(false,[false,false,false,true,true]),(false,[true,true,true,false]),(true,[true,false,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 287514367
  [(false,[false,false,true,false,false,true]),(false,[false,false,true,true,false]),(false,[false,true,true,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 287563519
  [(false,[false,false,true,false,false,true]),(false,[false,false,true,true,true]),(true,[false,true,true,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 287870397
  [(false,[false,false,true,false,false,true]),(false,[true,false,false,false,true]),(false,[false,false,true,true]),(false,[true,true,false]),(true,[true,true]),(true,[false]),(true,[])]
  .leaf)) 287967995
  [(false,[false,false,true,false,false,true]),(false,[true,false,true,false,false]),(false,[false,false,true,false]),(true,[false,true,true]),(true,[true,true]),(false,[true]),(true,[])]
  (.node (.node (.node .leaf 289574319
  [(false,[false,false,true,false,true,false]),(false,[false,false,true,false,true]),(false,[false,false,true,true]),(false,[true,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 289576703
  [(false,[false,false,true,false,true,false]),(false,[false,false,true,false,true]),(false,[false,true,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 289781311
  [(false,[false,false,true,false,true,false]),(false,[false,true,false,true,true]),(false,[true,true,false,true]),(true,[false,false,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 290065775
  [(false,[false,false,true,false,true,false]),(false,[true,false,true,false,false]),(false,[false,false,true,true]),(false,[true,false,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 290067695
  [(false,[false,false,true,false,true,false]),(false,[true,false,true,false,false]),(false,[false,true,false,true]),(false,[false,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 290100979
  [(false,[false,false,true,false,true,false]),(false,[true,false,true,false,true]),(false,[false,true,false,true]),(true,[false,true,true]),(true,[true,false]),(false,[true]),(true,[])]
  .leaf)))) 304453045
  [(false,[false,true,false,false,false,true]),(false,[false,true,false,true,true]),(false,[false,true,false,true]),(false,[true,true,false]),(true,[true,false]),(true,[false]),(true,[])]
  (.node (.node (.node (.node (.node .leaf 304551159
  [(false,[false,true,false,false,false,true]),(false,[false,true,true,true,false]),(false,[false,true,false,true]),(false,[false,true,true]),(true,[true,false]),(true,[true]),(true,[])]
  .leaf) 306580815
  [(false,[false,true,false,false,true,false]),(false,[false,true,true,false,false]),(false,[false,false,true,true]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 306581375
  [(false,[false,true,false,false,true,false]),(false,[false,true,true,false,false]),(false,[false,false,true,true]),(true,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 310707455
  [(false,[false,true,false,true,false,false]),(false,[false,true,false,true,false]),(false,[false,false,false,true]),(false,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 310712031
  [(false,[false,true,false,true,false,false]),(false,[false,true,false,true,false]),(false,[false,true,false,true]),(true,[false,true,true]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf) 318878334
  [(false,[false,true,true,false,false,false]),(false,[false,false,false,true,true]),(false,[true,true,false,false]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(false,[])]
  .leaf)) 318964991
  [(false,[false,true,true,false,false,false]),(false,[false,false,true,true,false]),(false,[false,false,false,true]),(false,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 337721711
  [(false,[true,false,false,false,false,true]),(false,[false,false,false,true,false]),(false,[true,true,true,false]),(false,[true,false,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 339777007
  [(false,[true,false,false,false,true,false]),(false,[false,false,false,false,true]),(false,[false,true,false,true]),(false,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 339873103
  [(false,[true,false,false,false,true,false]),(false,[false,false,true,false,false]),(false,[false,false,true,true]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  .leaf)) 339881327
  [(false,[true,false,false,false,true,false]),(false,[false,false,true,false,false]),(false,[true,false,true,true]),(false,[true,false,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 339913981
  [(false,[true,false,false,false,true,false]),(false,[false,false,true,false,true]),(false,[true,false,true,true]),(false,[false,true,true]),(true,[true,true]),(true,[false]),(true,[])]
  .leaf) 340264287
  [(false,[true,false,false,false,true,false]),(false,[true,false,false,false,false]),(false,[false,false,false,true]),(false,[true,false,true]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf))) 340338555
  [(false,[true,false,false,false,true,false]),(false,[true,false,false,true,false]),(false,[true,false,false,true]),(true,[true,false,true]),(true,[true,true]),(false,[true]),(true,[])]
  (.node (.node (.node (.node .leaf 344459467
  [(false,[true,false,false,true,false,false]),(false,[true,false,false,false,false]),(false,[false,false,true,false]),(false,[false,true,true]),(false,[false,true]),(false,[true]),(true,[])]
  .leaf) 346159855
  [(false,[true,false,false,true,false,true]),(false,[false,false,false,true,true]),(true,[true,true,true,false]),(true,[false,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 352463999
  [(false,[true,false,true,false,false,false]),(false,[false,false,true,false,false]),(false,[true,false,true,true]),(false,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 352849279
  [(false,[true,false,true,false,false,false]),(false,[true,false,false,false,false]),(false,[false,false,true,true]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 352914815
  [(false,[true,false,true,false,false,false]),(false,[true,false,false,true,false]),(false,[false,false,true,true]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 369233391
  [(false,[true,true,false,false,false,false]),(false,[false,false,true,false,false]),(false,[false,false,true,true]),(false,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)) 369664411
  [(false,[true,true,false,false,false,false]),(false,[true,false,false,false,true]),(false,[true,false,false,false]),(false,[true,true,false]),(false,[true,true]),(false,[true]),(true,[])]
  (.node (.node (.node .leaf 69535608832
  [(false,[false,false,false,false,false,true,true]),(false,[false,false,false,true,false,true]),(false,[false,true,false,true,false]),(false,[true,true,false,false]),(false,[false,false,false]),(false,[false,false]),(false,[false]),(false,[])]
  .leaf) 69536057471
  [(false,[false,false,false,false,false,true,true]),(false,[false,false,false,true,false,true]),(false,[true,true,false,false,false]),(false,[false,false,true,false]),(false,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 69538161791
  [(false,[false,false,false,false,false,true,true]),(false,[false,false,false,true,true,false]),(false,[true,true,false,false,false]),(false,[true,false,false,true]),(false,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 69543859951
  [(false,[false,false,false,false,false,true,true]),(false,[false,false,true,false,false,true]),(false,[false,false,true,true,false]),(false,[false,true,false,true]),(true,[false,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 69575356535
  [(false,[false,false,false,false,false,true,true]),(false,[false,true,true,false,false,false]),(false,[false,false,true,true,true]),(false,[true,true,false,false]),(false,[false,false,true]),(true,[true,false]),(true,[true]),(true,[])]
  .leaf)))))) 69575672095
  [(false,[false,false,false,false,false,true,true]),(false,[false,true,true,false,false,false]),(false,[true,false,false,false,true]),(false,[false,false,false,false]),(false,[true,false,false]),(false,[true,true]),(true,[true]),(true,[])]
  (.node (.node (.node (.node (.node (.node (.node .leaf 69575673791
  [(false,[false,false,false,false,false,true,true]),(false,[false,true,true,false,false,false]),(false,[true,false,false,false,true]),(false,[false,false,false,true]),(true,[true,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 69596623183
  [(false,[false,false,false,false,false,true,true]),(false,[true,false,false,false,true,false]),(false,[true,false,false,false,false]),(false,[true,true,false,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 69600554623
  [(false,[false,false,false,false,false,true,true]),(false,[true,false,false,true,false,false]),(false,[false,true,false,false,false]),(false,[true,false,true,true]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 70074542082
  [(false,[false,false,false,false,true,false,true]),(false,[false,false,false,true,true,false]),(false,[false,true,false,false,true]),(false,[true,false,true,false]),(false,[false,false,false]),(false,[false,false]),(false,[true]),(false,[])]
  (.node (.node .leaf 70075067055
  [(false,[false,false,false,false,true,false,true]),(false,[false,false,false,true,true,false]),(false,[true,true,false,false,true]),(false,[true,false,true,false]),(true,[false,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 70081157879
  [(false,[false,false,false,false,true,false,true]),(false,[false,false,true,false,false,true]),(false,[true,false,false,true,true]),(false,[false,true,true,false]),(true,[false,true,true]),(true,[true,false]),(true,[true]),(true,[])]
  .leaf)) 70081316991
  [(false,[false,false,false,false,true,false,true]),(false,[false,false,true,false,false,true]),(false,[true,true,false,false,false]),(false,[false,false,true,false]),(false,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 70112241407
  [(false,[false,false,false,false,true,false,true]),(false,[false,true,true,false,false,false]),(false,[false,false,true,true,true]),(true,[true,false,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 70137229295
  [(false,[false,false,false,false,true,false,true]),(false,[true,false,false,true,false,false]),(false,[false,false,false,true,false]),(false,[true,false,true,true]),(true,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 70380529279
  [(false,[false,false,false,false,true,true,false]),(false,[false,true,true,false,false,false]),(false,[false,false,false,true,true]),(false,[true,false,false,true]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 70431311351
  [(false,[false,false,false,false,true,true,false]),(false,[true,true,false,false,false,false]),(false,[true,false,false,false,true]),(false,[false,false,false,true]),(false,[true,true,true]),(true,[true,false]),(true,[true]),(true,[])]
  (.node (.node .leaf 71146740339
  [(false,[false,false,false,true,false,false,true]),(false,[false,false,false,true,false,true]),(false,[true,true,false,true,false]),(false,[false,true,true,false]),(true,[false,false,true]),(true,[true,false]),(false,[true]),(true,[])]
  .leaf) 71148312191
  [(false,[false,false,false,true,false,false,true]),(false,[false,false,false,true,true,false]),(false,[false,true,false,true,false]),(false,[false,true,false,true]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf))) 71173593727
  [(false,[false,false,false,true,false,false,true]),(false,[false,true,false,false,true,false]),(false,[false,true,true,false,true]),(true,[false,true,true,false]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node (.node (.node .leaf 71185927807
  [(false,[false,false,false,true,false,false,true]),(false,[false,true,true,false,false,false]),(false,[false,false,true,true,false]),(false,[false,false,true,true]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 71206838015
  [(false,[false,false,false,true,false,false,true]),(false,[true,false,false,false,true,false]),(false,[false,false,true,false,false]),(false,[false,true,true,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 71207228155
  [(false,[false,false,false,true,false,false,true]),(false,[true,false,false,false,true,false]),(false,[true,false,false,false,false]),(false,[false,true,false,false]),(true,[false,true,true]),(true,[true,true]),(false,[true]),(true,[])]
  .leaf)) 71978569599
  [(false,[false,false,false,true,true,false,false]),(false,[false,true,false,false,true,false]),(false,[false,false,false,true,true]),(true,[false,false,true,true]),(true,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 71978749231
  [(false,[false,false,false,true,true,false,false]),(false,[false,true,false,false,true,false]),(false,[false,true,false,false,true]),(false,[false,false,true,true]),(false,[true,false,false]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 71982744706
  [(false,[false,false,false,true,true,false,false]),(false,[false,true,false,true,false,false]),(false,[false,false,false,true,true]),(false,[false,false,false,true]),(false,[false,true,false]),(false,[false,false]),(false,[true]),(false,[])]
  .leaf)) 72026807927
  [(false,[false,false,false,true,true,false,false]),(false,[true,false,true,false,false,true]),(false,[false,false,false,true,true]),(true,[false,true,true,true]),(true,[false,false,true]),(true,[true,false]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 73333442495
  [(false,[false,false,true,false,false,false,true]),(false,[false,true,true,false,false,false]),(false,[false,false,true,true,true]),(false,[false,false,false,true]),(true,[true,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 73352196501
  [(false,[false,false,true,false,false,false,true]),(false,[true,false,false,false,false,true]),(false,[false,false,false,true,true]),(false,[true,true,false,false]),(false,[true,true,false]),(false,[true,false]),(true,[false]),(true,[])]
  (.node .leaf 73558003053
  [(false,[false,false,true,false,false,true,false]),(false,[false,false,false,false,true,true]),(false,[false,true,true,false,false]),(false,[false,false,true,true]),(false,[true,false,true]),(true,[false,true]),(true,[false]),(true,[])]
  .leaf)) 73564005741
  [(false,[false,false,true,false,false,true,false]),(false,[false,false,false,true,true,false]),(false,[false,false,false,true,true]),(false,[true,false,false,true]),(false,[true,false,true]),(true,[false,true]),(true,[false]),(true,[])]
  (.node (.node .leaf 73576730447
  [(false,[false,false,true,false,false,true,false]),(false,[false,false,true,true,false,false]),(false,[false,false,true,true,true]),(true,[false,false,true,true]),(true,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  .leaf) 73589228015
  [(false,[false,false,true,false,false,true,false]),(false,[false,true,false,false,true,false]),(false,[false,false,true,false,true]),(false,[false,false,false,false]),(false,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)))) 74101067111
  [(false,[false,false,true,false,true,false,false]),(false,[false,false,false,true,true,false]),(false,[false,true,false,false,true]),(false,[false,false,true,true]),(false,[true,false,true]),(true,[false,false]),(true,[true]),(true,[])]
  (.node (.node (.node (.node (.node .leaf 74109474463
  [(false,[false,false,true,false,true,false,false]),(false,[false,false,true,false,true,false]),(false,[false,true,false,false,true]),(true,[false,true,false,true]),(true,[false,true,false]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf) 74188914891
  [(false,[false,false,true,false,true,false,false]),(false,[true,true,false,false,false,false]),(false,[false,false,false,true,false]),(false,[false,false,false,false]),(false,[false,true,true]),(false,[false,true]),(false,[true]),(true,[])]
  (.node .leaf 74445115055
  [(false,[false,false,true,false,true,false,true]),(false,[true,false,true,false,true,false]),(false,[false,true,true,false,false]),(true,[false,false,true,true]),(true,[false,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)) 75168461487
  [(false,[false,false,true,true,false,false,false]),(false,[false,false,false,false,true,true]),(false,[false,false,true,true,true]),(false,[true,true,false,false]),(true,[false,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 75172784703
  [(false,[false,false,true,true,false,false,false]),(false,[false,false,false,true,false,true]),(false,[false,true,false,true,true]),(false,[true,false,true,false]),(true,[false,false,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 75174611277
  [(false,[false,false,true,true,false,false,false]),(false,[false,false,false,true,true,false]),(false,[false,false,false,true,true]),(false,[false,false,true,false]),(false,[true,false,true]),(false,[false,true]),(true,[false]),(true,[])]
  .leaf)) 77584707989
  [(false,[false,true,false,false,false,false,true]),(false,[false,false,false,false,true,true]),(false,[true,false,false,false,true]),(false,[true,true,false,false]),(false,[true,true,false]),(false,[true,false]),(true,[false]),(true,[])]
  (.node (.node (.node .leaf 77853102415
  [(false,[false,true,false,false,false,true,false]),(false,[false,false,false,false,true,true]),(false,[true,false,false,false,false]),(false,[false,true,false,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  .leaf) 77859040493
  [(false,[false,true,false,false,false,true,false]),(false,[false,false,false,true,true,false]),(false,[false,false,true,false,true]),(false,[true,false,true,true]),(false,[false,true,true]),(true,[false,true]),(true,[false]),(true,[])]
  (.node .leaf 78389655271
  [(false,[false,true,false,false,true,false,false]),(false,[false,false,false,false,true,true]),(false,[false,false,true,true,false]),(false,[true,true,false,true]),(true,[false,true,true]),(true,[false,false]),(true,[true]),(true,[])]
  .leaf)) 78402236023
  [(false,[false,true,false,false,true,false,false]),(false,[false,false,true,false,false,true]),(false,[false,false,true,true,false]),(false,[true,false,true,true]),(true,[false,false,true]),(true,[true,false]),(true,[true]),(true,[])]
  (.node (.node .leaf 78454459887
  [(false,[false,true,false,false,true,false,false]),(false,[true,false,false,false,true,false]),(false,[false,false,false,false,false]),(false,[false,false,true,true]),(false,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 79499187967
  [(false,[false,true,false,true,false,false,false]),(false,[false,true,false,true,false,false]),(false,[false,true,false,true,false]),(true,[false,true,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf))) 79503330941
  [(false,[false,true,false,true,false,false,false]),(false,[false,true,false,true,true,false]),(false,[false,true,false,false,true]),(false,[false,false,true,true]),(true,[false,false,true]),(true,[true,true]),(true,[false]),(true,[])]
  (.node (.node (.node (.node .leaf 81610809823
  [(false,[false,true,true,false,false,false,false]),(false,[false,false,false,false,true,true]),(false,[false,false,true,false,false]),(false,[true,false,false,false]),(false,[true,true,true]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf) 81611333855
  [(false,[false,true,true,false,false,false,false]),(false,[false,false,false,false,true,true]),(false,[true,false,true,false,false]),(false,[true,false,false,false]),(false,[false,true,true]),(false,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 81640096126
  [(false,[false,true,true,false,false,false,false]),(false,[false,true,false,false,false,true]),(false,[false,false,false,true,false]),(false,[false,false,false,false]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(false,[])]
  .leaf)) 86469878143
  [(false,[true,false,false,false,false,true,false]),(false,[false,true,false,false,false,false]),(false,[false,false,false,true,true]),(false,[true,false,false,false]),(false,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 86470328671
  [(false,[true,false,false,false,false,true,false]),(false,[false,true,false,false,false,false]),(false,[true,false,false,false,true]),(false,[false,false,false,false]),(false,[true,false,true]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf) 86975518463
  [(false,[true,false,false,false,true,false,false]),(false,[false,false,false,false,false,true]),(false,[false,true,false,true,false]),(false,[false,true,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 86975655599
  [(false,[true,false,false,false,true,false,false]),(false,[false,false,false,false,false,true]),(false,[false,true,true,true,false]),(false,[true,false,true,true]),(true,[false,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 86990106231
  [(false,[true,false,false,false,true,false,false]),(false,[false,false,true,false,false,false]),(false,[false,false,true,true,true]),(false,[true,false,true,true]),(true,[false,false,true]),(true,[true,false]),(true,[true]),(true,[])]
  .leaf) 87006975743
  [(false,[true,false,false,false,true,false,false]),(false,[false,true,false,false,false,false]),(false,[false,true,false,true,false]),(false,[false,true,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 87040724463
  [(false,[true,false,false,false,true,false,false]),(false,[true,false,false,false,false,false]),(false,[true,false,false,false,false]),(false,[false,false,true,true]),(false,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 88051229789
  [(false,[true,false,false,true,false,false,false]),(false,[false,false,false,false,true,false]),(false,[false,false,true,true,false]),(false,[true,false,false,true]),(false,[false,false,true]),(false,[true,true]),(true,[false]),(true,[])]
  .leaf) 90261596927
  [(false,[true,false,true,false,false,false,false]),(false,[true,false,false,false,false,false]),(false,[false,false,true,false,true]),(false,[true,false,true,false]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf))))) 90498638783
  [(false,[true,false,true,false,false,false,true]),(false,[false,true,false,false,false,true]),(false,[false,false,true,true,true]),(false,[true,false,false,false]),(true,[true,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node (.node (.node (.node (.node .leaf 35391438353279
  [(false,[false,false,false,false,false,false,true,true]),(false,[false,false,false,false,false,true,true]),(false,[true,true,false,false,false,false]),(true,[true,true,false,false,false]),(true,[true,true,false,false]),(true,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 35408314904911
  [(false,[false,false,false,false,false,false,true,true]),(false,[true,false,false,false,false,true,false]),(false,[true,false,false,false,false,false]),(false,[true,false,false,false,false]),(false,[true,true,false,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  (.node .leaf 35530759243773
  [(false,[false,false,false,false,false,true,false,true]),(false,[false,false,false,true,false,true,false]),(false,[true,true,false,false,true,false]),(false,[true,false,false,false,true]),(false,[false,false,false,true]),(true,[true,true,true]),(true,[true,true]),(true,[false]),(true,[])]
  .leaf)) 35532873172977
  [(false,[false,false,false,false,false,true,false,true]),(false,[false,false,true,false,false,true,false]),(false,[true,false,false,false,true,false]),(false,[true,false,false,false,true]),(false,[false,false,false,true]),(true,[true,true,true]),(true,[true,false]),(false,[false]),(true,[])]
  (.node (.node .leaf 35538751278781
  [(false,[false,false,false,false,false,true,false,true]),(false,[false,true,false,true,false,false,false]),(false,[false,true,false,true,false,true]),(false,[false,true,false,true,false]),(true,[false,false,true,true]),(true,[false,true,false]),(true,[true,true]),(true,[false]),(true,[])]
  .leaf) 35601294594279
  [(false,[false,false,false,false,false,true,true,false]),(false,[false,false,true,false,false,false,true]),(false,[false,true,false,true,false,false]),(false,[false,true,false,false,true]),(false,[false,true,false,false]),(false,[false,true,true]),(true,[false,false]),(true,[true]),(true,[])]
  .leaf)) 35614148601965
  [(false,[false,false,false,false,false,true,true,false]),(false,[true,false,false,false,false,false,true]),(false,[false,false,false,true,false,true]),(false,[true,true,false,true,false]),(false,[true,false,true,false]),(false,[false,false,true]),(true,[false,true]),(true,[false]),(true,[])]
  (.node (.node (.node .leaf 35809296364087
  [(false,[false,false,false,false,true,false,false,true]),(false,[false,false,true,true,false,false,false]),(false,[false,false,false,false,true,true]),(false,[false,false,true,true,true]),(false,[true,true,false,false]),(true,[false,false,false]),(true,[true,false]),(true,[true]),(true,[])]
  .leaf) 35822183321215
  [(false,[false,false,false,false,true,false,false,true]),(false,[true,false,false,true,false,false,false]),(false,[false,false,false,true,false,false]),(false,[false,false,true,true,false]),(false,[false,false,true,true]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 35876959343279
  [(false,[false,false,false,false,true,false,true,false]),(false,[false,false,true,false,true,false,false]),(false,[false,false,true,false,true,true]),(false,[true,false,true,false,true]),(true,[false,true,false,false]),(true,[false,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)) 35889355077229
  [(false,[false,false,false,false,true,false,true,false]),(false,[true,false,false,false,false,true,false]),(false,[true,false,false,false,true,false]),(false,[false,false,true,false,true]),(false,[true,true,false,true]),(true,[false,false,true]),(true,[false,true]),(true,[false]),(true,[])]
  (.node (.node .leaf 35890131228327
  [(false,[false,false,false,false,true,false,true,false]),(false,[true,false,false,false,true,false,true]),(false,[false,true,false,true,false,false]),(false,[false,true,false,true,true]),(true,[false,true,false,true]),(true,[false,true,false]),(true,[false,false]),(true,[true]),(true,[])]
  .leaf) 35890928469951
  [(false,[false,false,false,false,true,false,true,false]),(false,[true,false,false,true,false,false,false]),(false,[false,true,false,false,false,false]),(false,[true,false,true,false,true]),(true,[false,false,false,true]),(true,[true,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf))) 36355665707511
  [(false,[false,false,false,true,false,false,false,true]),(false,[false,false,false,true,false,true,true]),(false,[true,true,false,true,false,false]),(false,[true,false,true,false,false]),(true,[false,false,false,false]),(false,[true,true,true]),(true,[true,false]),(true,[true]),(true,[])]
  (.node (.node (.node (.node .leaf 36370322331061
  [(false,[false,false,false,true,false,false,false,true]),(false,[true,false,false,false,false,true,false]),(false,[false,false,false,false,false,true]),(false,[false,true,false,false,true]),(false,[false,true,false,true]),(false,[true,true,false]),(true,[true,false]),(true,[false]),(true,[])]
  .leaf) 36423763922215
  [(false,[false,false,false,true,false,false,true,false]),(false,[false,false,false,true,false,false,true]),(false,[false,false,true,true,false,false]),(false,[false,false,true,false,true]),(false,[false,false,true,true]),(false,[true,false,false]),(true,[false,false]),(true,[true]),(true,[])]
  (.node .leaf 36424550894447
  [(false,[false,false,false,true,false,false,true,false]),(false,[false,false,false,true,true,false,false]),(false,[false,false,false,false,true,true]),(false,[true,false,true,false,true]),(true,[false,false,true,false]),(true,[true,false,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)) 36561456830119
  [(false,[false,false,false,true,false,true,false,false]),(false,[false,false,false,true,false,true,false]),(false,[false,false,false,true,false,true]),(false,[false,true,false,true,true]),(false,[false,true,false,true]),(true,[false,true,false]),(true,[false,false]),(true,[true]),(true,[])]
  (.node (.node .leaf 36834455620223
  [(false,[false,false,false,true,true,false,false,false]),(false,[false,false,false,false,false,true,true]),(false,[false,false,false,true,false,true]),(false,[false,true,false,false,true]),(false,[false,false,true,false]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 36834470643519
  [(false,[false,false,false,true,true,false,false,false]),(false,[false,false,false,false,false,true,true]),(false,[false,false,true,true,false,false]),(false,[true,false,false,true,true]),(true,[false,false,false,true]),(true,[true,false,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 36838482092719
  [(false,[false,false,false,true,true,false,false,false]),(false,[false,false,true,false,false,true,false]),(false,[false,false,false,true,false,true]),(false,[false,false,true,true,true]),(false,[true,false,false,false]),(true,[false,true,false]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 36839032046207
  [(false,[false,false,false,true,true,false,false,false]),(false,[false,false,true,false,true,false,false]),(false,[false,false,true,false,true,true]),(false,[true,false,true,true,false]),(true,[false,false,false,false]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 37471509323711
  [(false,[false,false,true,false,false,false,false,true]),(false,[true,false,false,true,false,false,false]),(false,[true,false,false,false,false,false]),(false,[false,false,false,false,true]),(false,[false,true,true,true]),(true,[true,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 37521682723823
  [(false,[false,false,true,false,false,false,true,false]),(false,[false,false,false,false,false,true,true]),(false,[false,true,false,true,false,false]),(true,[false,false,false,true,true]),(true,[true,true,false,false]),(true,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 37525724975983
  [(false,[false,false,true,false,false,false,true,false]),(false,[false,false,true,false,false,true,false]),(false,[false,true,true,true,false,false]),(false,[false,false,false,true,true]),(true,[false,true,false,false]),(true,[true,false,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 37526253928783
  [(false,[false,false,true,false,false,false,true,false]),(false,[false,false,true,false,true,false,false]),(false,[false,true,true,false,false,false]),(false,[true,false,false,true,false]),(false,[false,false,false,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  .leaf)))) 37539155029359
  [(false,[false,false,true,false,false,false,true,false]),(false,[true,false,false,false,true,false,false]),(false,[true,false,false,false,false,false]),(false,[false,false,false,false,false]),(false,[true,false,true,true]),(false,[true,false,true]),(true,[false,true]),(true,[true]),(true,[])]
  (.node (.node (.node (.node (.node .leaf 37679752806603
  [(false,[false,false,true,false,false,true,false,false]),(false,[true,false,true,false,false,false,false]),(false,[false,false,false,false,true,false]),(false,[true,false,false,false,false]),(false,[false,false,false,false]),(false,[false,true,true]),(false,[false,true]),(false,[true]),(true,[])]
  .leaf) 38234477461351
  [(false,[false,false,true,false,true,true,false,false]),(false,[true,true,false,false,false,true,false]),(true,[false,false,false,false,true,true]),(true,[false,false,true,false,false]),(true,[true,true,true,true]),(true,[true,false,true]),(true,[false,false]),(true,[true]),(true,[])]
  (.node .leaf 38484553304061
  [(false,[false,false,true,true,false,false,false,false]),(false,[false,false,false,false,true,true,false]),(false,[false,true,false,false,false,true]),(false,[false,false,false,true,false]),(false,[false,false,false,true]),(true,[true,true,true]),(true,[true,true]),(true,[false]),(true,[])]
  .leaf)) 38485335740031
  [(false,[false,false,true,true,false,false,false,false]),(false,[false,false,false,true,false,false,true]),(false,[false,false,false,true,true,false]),(false,[false,true,false,false,false]),(false,[false,false,true,true]),(true,[false,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 38485336033023
  [(false,[false,false,true,true,false,false,false,false]),(false,[false,false,false,true,false,false,true]),(false,[false,false,false,true,true,false]),(false,[true,false,false,false,true]),(false,[false,false,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 39657650973631
  [(false,[false,true,false,false,false,false,false,true]),(false,[false,false,true,true,false,false,false]),(false,[true,false,false,false,false,true]),(true,[false,false,true,false,true]),(true,[true,false,true,false]),(true,[true,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 39662625554109
  [(false,[false,true,false,false,false,false,false,true]),(false,[false,true,false,true,false,true,false]),(true,[true,false,false,true,false,true]),(true,[false,true,false,false,true]),(true,[true,true,true,true]),(true,[false,true,false]),(true,[true,true]),(true,[false]),(true,[])]
  (.node (.node (.node .leaf 39666312960767
  [(false,[false,true,false,false,false,false,false,true]),(false,[false,true,true,true,false,false,false]),(true,[false,false,false,false,true,true]),(true,[true,true,true,false,false]),(true,[false,true,true,false]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 39874745145087
  [(false,[false,true,false,false,false,true,false,false]),(false,[true,false,false,false,false,false,true]),(false,[false,false,false,false,false,false]),(false,[false,true,false,true,false]),(false,[false,true,false,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  (.node .leaf 40134104435503
  [(false,[false,true,false,false,true,false,false,false]),(false,[false,false,false,false,true,true,true]),(false,[false,true,true,false,false,false]),(false,[true,false,false,true,true]),(true,[false,false,true,false]),(true,[true,false,false]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf)) 40134892488797
  [(false,[false,true,false,false,true,false,false,false]),(false,[false,false,false,true,false,true,false]),(false,[false,true,false,false,false,false]),(false,[false,false,true,false,true]),(false,[false,false,true,false]),(false,[false,false,true]),(false,[true,true]),(true,[false]),(true,[])]
  (.node (.node .leaf 40137577058559
  [(false,[false,true,false,false,true,false,false,false]),(false,[false,false,true,false,true,false,false]),(false,[false,true,false,false,false,false]),(false,[false,true,false,true,true]),(true,[false,true,false,false]),(false,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 40685656460287
  [(false,[false,true,false,true,false,false,false,false]),(false,[false,false,false,true,true,false,true]),(true,[true,true,false,false,false,false]),(true,[true,false,false,true,true]),(true,[false,false,true,false]),(true,[true,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf))) 40694817358295
  [(false,[false,true,false,true,false,false,false,false]),(false,[false,true,true,false,false,false,false]),(false,[false,false,false,false,false,true]),(false,[false,false,true,false,false]),(false,[false,false,false,false]),(false,[true,true,true]),(false,[true,false]),(true,[true]),(true,[])]
  (.node (.node (.node (.node .leaf 41799158865759
  [(false,[false,true,true,false,false,false,false,false]),(false,[true,false,false,false,false,true,false]),(false,[false,false,false,false,false,false]),(false,[false,true,false,false,false]),(false,[false,true,true,true]),(true,[true,false,true]),(false,[true,true]),(true,[true]),(true,[])]
  .leaf) 41802916727257
  [(false,[false,true,true,false,false,false,false,false]),(false,[true,false,true,false,false,false,false]),(false,[false,false,false,false,false,false]),(false,[false,false,false,false,true]),(false,[false,false,true,false]),(false,[true,true,true]),(false,[true,true]),(false,[false]),(true,[])]
  (.node .leaf 44126504750975
  [(false,[true,false,false,false,false,false,true,false]),(false,[false,true,false,false,false,false,false]),(false,[false,false,false,true,false,true]),(false,[false,true,false,false,false]),(false,[false,false,true,true]),(true,[true,false,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 44135118045535
  [(false,[true,false,false,false,false,false,true,false]),(false,[true,false,false,false,false,false,false]),(false,[false,true,false,false,false,false]),(false,[true,false,false,false,true]),(false,[false,false,false,false]),(false,[true,false,true]),(false,[true,true]),(true,[true]),(true,[])]
  (.node (.node .leaf 44272590523887
  [(false,[true,false,false,false,false,true,false,false]),(false,[true,false,false,false,false,false,false]),(false,[true,false,false,false,false,false]),(false,[true,false,false,false,false]),(false,[false,false,true,true]),(false,[true,true,true]),(true,[false,true]),(true,[true]),(true,[])]
  .leaf) 44543121065919
  [(false,[true,false,false,false,true,false,false,false]),(false,[false,true,true,false,false,false,false]),(false,[false,false,false,true,true,true]),(false,[true,false,false,false,true]),(false,[false,false,false,true]),(true,[true,true,false]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf)) 45081086592247
  [(false,[true,false,false,true,false,false,false,false]),(false,[false,false,false,false,true,false,false]),(false,[false,true,false,false,false,true]),(false,[false,true,true,true,false]),(false,[false,false,false,true]),(false,[false,true,true]),(true,[true,false]),(true,[true]),(true,[])]
  (.node (.node (.node .leaf 45081126184167
  [(false,[true,false,false,true,false,false,false,false]),(false,[false,false,false,false,true,false,false]),(false,[true,false,false,true,false,false]),(false,[false,false,true,true,false]),(false,[true,false,false,true]),(false,[false,true,true]),(true,[false,false]),(true,[true]),(true,[])]
  .leaf) 45088585682687
  [(false,[true,false,false,true,false,false,false,false]),(false,[false,true,false,false,false,false,false]),(false,[false,false,true,false,false,true]),(false,[false,false,true,false,false]),(false,[false,false,true,true]),(true,[false,true,true]),(true,[true,true]),(true,[true]),(true,[])]
  .leaf) 46181654764733
  [(false,[true,false,true,false,false,false,false,false]),(false,[false,false,false,true,false,false,false]),(false,[false,false,true,false,false,true]),(false,[false,false,false,false,true]),(false,[false,true,true,true]),(false,[false,true,false]),(true,[true,true]),(true,[false]),(true,[])]
  (.node (.node .leaf 46196685348111
  [(false,[true,false,true,false,false,false,false,false]),(false,[true,false,false,false,false,false,false]),(false,[false,false,true,false,false,false]),(false,[false,true,false,true,false]),(false,[false,true,true,true]),(false,[true,false,false]),(false,[false,true]),(true,[true]),(true,[])]
  .leaf) 48382810886479
  [(false,[true,true,false,false,false,false,false,false]),(false,[false,false,true,false,false,false,false]),(false,[false,false,false,false,true,false]),(false,[false,false,false,true,true]),(false,[false,true,false,false]),(false,[true,false,true]),(false,[false,true]),(true,[true]),(true,[])]
  .leaf)))))))

theorem patterns_good : patterns.good = true := by decide +kernel

end SubcubicPacking.Search
