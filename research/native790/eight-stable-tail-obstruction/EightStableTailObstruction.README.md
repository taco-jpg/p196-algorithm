# Full original period8 growth4 normalized left return exclusion
Native #790. Exact compact backward invariant from original correlated stable-tail path (prior immutable 1501cc358a553acd2f4e388cf10d3ea471f73058). StableColumnPorts gives whole-row shared trial scan ports: f enters from spatial left, r exits reverse carry toward left, d previous reverse digit (root d=1). Flat next temporal output uses same-column digit pair, growth uses delayed reverse digit. Two stable tail cells give exact homogeneous middle cut. AlternatingPairBack gives tiny original local inverse arithmetic for flat+growth pairs. At phase6 target invariant f_even=r_even=0,r_odd=1,d_odd+f_odd=4, pair inverse either (6,12) correct odd forward carry or (1,3) wrong. Prior growth contributes >=2 so wrong impossible. Phase12 dual invariant f_even=r_even=1,r_odd=0,d_odd+f_odd=6; pair inverse either (12,6) correct or (17,15) wrong. Prior growth forward<=7 and delayed<=9 excludes17. Cyclic temporal wrap respected. Exact source invariant backwards by AlternatingBackInvariant, root impossible (phase6 delayed1+forward0!=4; phase12 forward0!=1). EightStableTailObstruction chooses ONE reverse boundary bit per whole row from supplied exact prefix trial, links all columns, and excludes all stable-tail paths, then via previous T8_G4_tail_iff proves no_left_G4_T8, no_fusion_G4_T8, no_checkFusion_G4_T8 at arbitrary legal original widths and both phases. Stronger than opposed both-positive. No actual196, right/sep assumptions, all-N, other-period claim. 
Diagnostic only: a bounded forward port exploration reached10008 states without terminal; a backward exploration had32 states (two stable +30 dead). Neither is used as a proof. Initial unsplit local omega was interrupted, replaced by exact separated cases. No arbitrary width scan or finite graph assumption in final proof.
All four strict Lean4.19.0 source compiles -j1 -DwarningAsError=true and same-object official lean4checker replay exit0; 12 printed principal endpoints only permitted axioms. 
AlternatingPairBack
c3b73c97e172bf9a3e69490044c34e1306e7aba6daf2864e1157373140ae0b97  AlternatingPairBack.lean
a9d9dd4627898daa43bd5146ce74352afaed65076f7bf51c2d54d819844e634b  AlternatingPairBack.olean.gz
StableColumnPorts
9c8e4558c254ddd148b2ba674f4dcf1140e8f0af00d587138119e01d863cfc66  StableColumnPorts.lean
e66861397467364cc86ad052db95b0558d603e9ebd003ed2e586b030b6d8b3b7  StableColumnPorts.olean.gz
AlternatingBackInvariant
b74d88bf75adbdab500b5cf743bdb2948f8ed826f1d4c31dfdd9edaadf40c789  AlternatingBackInvariant.lean
adb9774ccafc0678956ae5054f30627e6029cff2bf3a820143ecf80400c114e9  AlternatingBackInvariant.olean.gz
EightStableTailObstruction
ed189ced11316a176876a5ecc27573564651630a287aa5099035a3225fde04d2  EightStableTailObstruction.lean
c03f8f6c7e5351f3b919e354ec484a8902d290f94e6ff20072307227fc966654  EightStableTailObstruction.olean.gz
