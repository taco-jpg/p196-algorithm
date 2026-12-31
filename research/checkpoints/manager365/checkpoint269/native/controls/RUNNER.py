#!/usr/bin/env python3
"""Fixed one-target nine-arm adapter; original strict/replay/full-audit engine."""
import base64, gzip, hashlib, io, json, os, re, resource, signal
import subprocess, sys, tarfile, time, traceback, urllib.request, zlib
from pathlib import Path, PurePosixPath
MODULE = "P196.Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit"
REPO = "taco-jpg/p196-algorithm"
TASK = "p196-root949-small-z-low-r3-ancestral-boundary"
BRANCH = "ci/root949-three-four-ten-native"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
FIXED_TARGETS = json.loads(r'''[
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit",
    "source_git_blob": "2d4d8984dcb501e9403bd02b69a50f72383d2255",
    "audit_git_blob": "980226cd765777f1ae27e2cc1bc6b224fe55464b",
    "imports": [
      "P196.Direct196Overflow.BThreeFourTenSaturated",
      "P196.Direct196Nongrowth.KFourUnitFourEarlierImageCore"
    ],
    "audit_module": "ImportedAudits.Root949EarlierThirdNineOrbit",
    "audit_examples": 1,
    "audit_arguments": 10,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit.actual_coupled_earlier_third_nine"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit.actual_coupled_earlier_third_nine"
    ]
  }
]''')
FIXED_PROVIDER_BINDINGS = json.loads(r'''[["P196.Agent104P620Witness.PrefixCertificate","lean",7753,"2b125b95c61604da41821eee4e58ce9a50f4039a7e43117a42194e6560adfca9","ad2f0d745b82ac796e7008894254f753ee396817"],["P196.Agent104P620Witness.PrefixCertificate","olean",353120,"3e3da072918e47138b09d3844b06d6d8945620805b5516a47c3ccdc1bcc11278","4ca0c39cefaea177d70e9ac91f151f106c61b44d"],["P196.Agent104P620Witness.PrefixInverse","lean",10333,"0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e","c9ba79545ec486297946c418014190f1e6f3a1f0"],["P196.Agent104P620Witness.PrefixInverse","olean",621872,"d779a5706f135900b3e3020bfa39db83b1a95714706f1433af64befa24ed95cc","041e8cd73f6159c35361b55dcd1cb7591a36702f"],["P196.Agent104P620Witness.LongRowsBase","lean",1088,"42eaa76087cdb47ffbfaeb49ee13e09120fc1ed0ea16034703cef6e85f9fb59a","431a6c7377bffbf8e1e0f8fed58c025b791c7f7e"],["P196.Agent104P620Witness.LongRowsBase","olean",37288,"2f7b1c2642209bb72f042266b06973bc554a5aff23b7bd10add34380a83ddca5","2c3b7c3c86f189813473bd103b4f891e6926cbd5"],["P196.Agent104P620Witness.FastInverse","lean",7070,"5687c6ff30c63fe23eaf807aa1b53b52fbb2ab318bc53e583894bfa730685e38","a5e80f654296ce09aae0d129ece2f3448e74c8b4"],["P196.Agent104P620Witness.FastInverse","olean",551568,"f522f5c7b5b2cab22727ebf65aa41b40f38b4fef402fa9122e4471ebf5cde6f8","1bf4076b4a42ceceea7038b082173613cf6bbba7"],["P196.Agent104P620Witness.FastRowsBase","lean",853,"d8d6594dc14fbd827e2a8e1937b0729b64e0aa33f54378428b7d527df812446f","9758211e88204abc6b892f460bf6c0dac386c406"],["P196.Agent104P620Witness.FastRowsBase","olean",42512,"0445899cef56f19924247ff14cbcfde8b738c928118ac2753860ed9a884f2fe3","e39631b29243c0436891f9e3731cf3008e471a8c"],["P196.Agent117P2641.Agent124FastPred","lean",8157,"d55da586d84aaa176794e56b1ef66cfb798da83ec950071685f6b39d42f7c425","33e346f1b60ada17e1a47e9aa2138b3cdbdcb1b8"],["P196.Agent117P2641.Agent124FastPred","olean",435480,"272cd17aa36f824543bc30c0f50e7ab45c18255fe2a378a5ebc37f538a2f31dc","df970c41e3fc303435155f041960fe7e17f1a703"],["P196.Direct196Overflow.ZeroGapA","lean",4677,"0123f64845508b2afa25a575c875139641129b4671a783cfb6fee14ebac8bae7","214ad919e544f1f0c7b1ceaf873cc497da4e50b9"],["P196.Direct196Overflow.ZeroGapA","olean",289528,"d276f585a7e5f5b2578ed4c0bccf46aba0acd061cd0b5d6b0e44440a72ab5e5d","f0f1a76b3848917cc206f1e7c778d9ae3c6fc652"],["P196.Direct196Overflow.ZeroGapB","lean",4250,"54c7c63bfb761b9e026a0d89ce9741270724ead47aad0f6770d6c0e1786bc030","e814090f9c39f35c99f4eef0abdaa6bdd4c298f3"],["P196.Direct196Overflow.ZeroGapB","olean",202680,"30d530fba92056a84014b19e3f0a8eecf05e87e3ab475ffb229072a9beeacbca","7951ad9098a4d20397667b5298c38f8d31fc66ce"],["P196.Foundations.LychrelDigitSums","lean",218799,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","8a865176625283648a8a20dd2411ed77670eb0a2"],["P196.Foundations.LychrelDigitSums","olean",13922984,"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","63f80c5d3211e3835241337b7622593246519fb3"],["P196.Agent104P620Witness.ActualPrefix","lean",12661,"12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5","bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647"],["P196.Agent104P620Witness.ActualPrefix","olean",976840,"9c5fe30a4f93795dd654a0b8366a608b588fb007d7d984142d85902dd855de16","7cd926df87bdca9f2e8066fec3d81d6abe41bb80"],["P196.Direct196Overflow.ZeroGapBActual","lean",2419,"103666f822c48a9488106f82b1f4a7a429ab02917e8e6fe1224e125d0d0fb832","a7c8d8e6d3e1d7e53f594e863488e070820c9af6"],["P196.Direct196Overflow.ZeroGapBActual","olean",121880,"3c796a8fa312eacd64583acd24ab37508eb98e2e65581aeaa5093b98e455f31c","4500e55c53cfa170db3a58d7ab65a29eefed97f3"],["P196.Direct196Overflow.ZeroGapAActual","lean",1511,"24ad8f3df25db7b72ca2d66a40eeaba13188db1f9b48c4f318cef7ca599dd0ff","2d330a5f8887f3d3f84233a6f942c7d4e0ab6a1b"],["P196.Direct196Overflow.ZeroGapAActual","olean",70360,"0d8afda527ef3a23c42ee1be38d23d286d64a0ba3e8a17d24a2782b227ab0cb3","fab31c65d8f4d8ea14fa5d022f0cb7b16c46b2da"],["P196.Agent104P620Witness.PalindromeBridge","lean",7688,"67810ebba4444aaa82bfe4824fe761ab39bcbecc2586c7f31cfe045c99810ea8","0d9ed78cb9e12252b4e6564e61e362d4a36b5f81"],["P196.Agent104P620Witness.PalindromeBridge","olean",194472,"9dd932cb8bd3371a40736759050e85dcc96438fbc44c34623de628d476980890","9020e039adf586a44ef3e9332b7177c2957fda67"],["P196.Agent104P620Witness.ShortBoundary","lean",11729,"99a6ef062750ce50ee1ffa11bcf178e5dca628b2a219d944fe6c1995c251132b","122f92db189b242d8cb2d2ebeff7f0db28f77f34"],["P196.Agent104P620Witness.ShortBoundary","olean",1088544,"a3a69b971ddfe891cf7629ae9ea7780b5bcfe3ce617bcb68559a32ab80244dd6","cf2ad717112a85443d9f651d180f1751bb74aedf"],["P196.Agent104P620Witness.Agent124PrefixK","lean",19080,"af9f666849f967a71b7f8fe7b7bff6f6bdf16395faeb4c2380270c52dde214f8","9d68408664dbc5d4f2ef39015b5cb0cbb7a37397"],["P196.Agent104P620Witness.Agent124PrefixK","olean",972352,"4e0e3c8241a7204f46211cb5180c6c6570b924716c73810964198f578dfb4d19","2fa751064d35e06e30317a6ee8f85314454b8ca4"],["P196.Direct196Overflow.ZeroGapBWhole","lean",5028,"8e15e501de3ac66c11a247b0d0016c60e6e32e813d22b9edc2cb6dc3cab9ff19","f7048144dff964a3e9a70cb44b13dd24a2e8be42"],["P196.Direct196Overflow.ZeroGapBWhole","olean",335408,"b58095c4a95a9287987843098093d8dce62b69e0c365e30b6b26ea5d6ae5b6cd","c7df3ced9d558fdd6cd0527596b84cc5a2bd9a8f"],["P196.Direct196Overflow.ZeroGapAWhole","lean",4217,"f2bb631185010bb504ed231c2ec81caf67f77eedee0212c6ecc4662aa07e64d3","3006b70420fca0f6586c3bdf5c115c78d91f2914"],["P196.Direct196Overflow.ZeroGapAWhole","olean",318584,"c4b706f52b5e2a741117a32aea68d43fe73f7e35e31fba76eafeb0e4b666139d","db97531b6ed96d36c714c8c74e2453422784dd9c"],["P196.Direct196Overflow.ZeroGapAImageWidth","lean",3365,"1458c5b58c9944f572bca39860a3a4efbdc3c13d2995c2fb1cb11b68fc9d9932","4f3317f307c3b922ab4778abea36368dc8cbc1e6"],["P196.Direct196Overflow.ZeroGapAImageWidth","olean",254744,"0ce9fb9b586971217d23d65b008e65042e68882eb2ff2106a353e37196e44771","01e3da4a66421f573508d2a8d82173cb18493b96"],["P196.Agent117P2641.Agent124PrefixR","lean",5673,"1b5b038f33f0c0221d7c70215aa5981d6d02d7b5f4ab80315a94c6975a3400f7","187ee398deddde7422de05ac3a197655e6cb774f"],["P196.Agent117P2641.Agent124PrefixR","olean",201352,"6fe5615e4fd1b9fb7a385654770c5394dd0bb5fbf0f88f06af1776a6d9f90b7b","e62d8cc537ba796beb3d794b0d859fbe2a7456c6"],["P196.Agent117P2641.Agent124CodeCert","lean",16407,"9509a0dae4d4726411d4e6599a420f14553ab47b73a1d36190931dd617f39495","f1234771c7942a5af9dc0f08731f2f2c1e9818c0"],["P196.Agent117P2641.Agent124CodeCert","olean",860072,"c8d2a48fd98fbad991315a54cc918e8bb24281412c29dd45f5c5740c5509a395","3c14a16ab4b80a7a03022270aae3eee83f5aaced"],["P196.Agent124ForwardInvariant.A124W3Data000","lean",47093,"a187a2ca29a66df8b9c0946d13723c4afa374835651cd46b790932296718a7d6","e67df34f67fd8800f7549e0733b242be34324fb2"],["P196.Agent124ForwardInvariant.A124W3Data000","olean",2173120,"febfc46adde892a1576cb43af4c004958fae00c8a630e8509833be59add95063","2b93298285ce818bbfabf19c444b41c46aa40299"],["P196.Agent124ForwardInvariant.A124W3Data001","lean",48686,"4cfd2e35e2983b66b6671ca070975994ed5022237fbcd29dd9316b75ec73aeae","e8fc3151f65252daa0b29411f66444c55aeef128"],["P196.Agent124ForwardInvariant.A124W3Data001","olean",2172064,"72522f9a246da35088a2141ce3793ac01ebad90f0d56a99ea2bde8394c7d97b5","4ba24867f2dc326203e31d6e6ce5655c268760d7"],["P196.Agent124ForwardInvariant.A124W3Tree","lean",774,"c6c129d427e2b87fa3a17ed5951d3918ec5c33def5e8bac2599a3f8f7c81d0a6","46db660016cf59b08212b170d08a1fcf6f1dd273"],["P196.Agent124ForwardInvariant.A124W3Tree","olean",41144,"4118c012b2cccc8a4d65e69a1d80999f8ad62c7553538f79c9e8b57deedf6f74","79ade79403db5e83bb3f5ac8e249d645ab974242"],["P196.Agent117P2641.Agent124LeadOne","lean",7463,"b97445e66ecd32ce441cfc65eb07a9c798ee069a3fadd1b64be93dabaee80a58","a4124680dba7cca16a68fee3c91d84381c9a7237"],["P196.Agent117P2641.Agent124LeadOne","olean",321872,"2b7d980295b37489d8325f3a8d39039335d164ea1022892f8d0ccf059d738dd5","c3e46bccbcedc29180c494c13965600eccd66d3c"],["P196.Agent117P2641.Agent124PrefixL","lean",10080,"cbe4a61984667ae8ffca3d2c6fcdcdd4aa7b2559d93139727a53d26252f18e33","17fc2a9f8d1c60db1e86e4edeca3e4ef02470b50"],["P196.Agent117P2641.Agent124PrefixL","olean",658384,"ecf18abb69279ba955decba9ba45582b71a709a23eeb91fe8f2a061b67b5ac7c","ff5101bfaf89714ca7feed05018ea33ea076fccb"],["P196.Agent124ForwardInvariant.Agent124Forward","lean",8542,"b999af4fce6bebefbc517522d2d6489c43b74626fef3ba6bdb388e6e39a83453","81b4aa1677282a13aea40acec8a3209b0664ba31"],["P196.Agent124ForwardInvariant.Agent124Forward","olean",348656,"12a647c550d88b4ccaf09a6a6bd6cfcfbfedf19fdbdc8d5faef55f2d89a1a0ca","0fe8270501e0d0e44091f2548617af09a1ba9421"],["P196.Agent124ForwardInvariant.A124W3Fwd000","lean",743,"4545dbb660cefe0ce667ae1eae0fd38c7885009f552298cfe8abcf8049a8cc1e","b0352393da7bf068b1c34e1b3d24d9bdc00325ed"],["P196.Agent124ForwardInvariant.A124W3Fwd000","olean",26960,"a23de947b60f5e18230ed9013b1aa7d546a40bb82509dc24fd32a2ce53d88188","ac91aadba3824277ddd7af349b2808800da5f8e9"],["P196.Agent124ForwardInvariant.A124W3Fwd001","lean",743,"945c2c2c9f4457ef9509cefad0280725c3aca9957e44b738240b40e6495df651","8dfcf714a7cc5c5e8528238360ab1e5a4f15e044"],["P196.Agent124ForwardInvariant.A124W3Fwd001","olean",26960,"ce2e0d336e5e6da46b38a87a716f168bb1d417ef43974e498301f287ae885d22","532db70b5b1834c929eb844247c84802c92a22ed"],["P196.Agent124ForwardInvariant.A124W3Fwd002","lean",743,"6ffa4a6aeef7c4b7af19be18b9917b9bb8a3f6e824df03410b2c9189d105432c","6594ac38d1364dc501ede6d145ce84939dc059f3"],["P196.Agent124ForwardInvariant.A124W3Fwd002","olean",26960,"0923f24ae7163211930fdac65ba5e3b49c04aaa68f76572d7c312cbd0bce9268","ed308be9d313f2a8f223f82160215ffdea907f10"],["P196.Agent124ForwardInvariant.A124W3Fwd003","lean",743,"fa42c6dc597490673a17af1dc9ae15298d1142f17e941e38b5545b69f960c101","8c2f10fa78445b118ca89ea0c9484f356c2f7c89"],["P196.Agent124ForwardInvariant.A124W3Fwd003","olean",26960,"1578f59bee05a454d2d9e26efeff76e9ee4a7d16f4003ec5721c62d61fd047e7","3f53ae0f39a2bfac2d2fb7b51db950802ed14be8"],["P196.Agent124ForwardInvariant.A124W3Branch","lean",1422,"c2fd0d5303e7a8a1e189df7aa20a1c07124984a01e435ad517170a3320d7a921","67c568fe4700c5ba9fbd028071e4b85a37145055"],["P196.Agent124ForwardInvariant.A124W3Branch","olean",38072,"06f9dc53459f00628959e97653762ec8a93e20902d6fd0ee08382dc8ed524394","9ab3519f75acfe46732ffaba36a166252b203065"],["P196.Agent124ForwardInvariant.A124W3Final","lean",1816,"f2b990f651f121dc8c0036b586175e16ecee9c35590efc5e8fa57be1b1d6dd7c","1a0a060799de7456027e361da08047cc64fc0e4a"],["P196.Agent124ForwardInvariant.A124W3Final","olean",46480,"a5fae2649b3a64d32726e21c08eec19abc7f933618373a4043f9648ca5cd70de","27bed097414469f260174088a949a9523cb368bc"],["P196.Direct196Overflow.ForwardPrefix","lean",5027,"8bcda9bd08518591b79c05323dac515eed865c9fded8334851c2eedf855d8271","184ab69243849aff1ccc1cf83d5f2e69abb19f5d"],["P196.Direct196Overflow.ForwardPrefix","olean",176856,"e590dbdcccdb717c69f66beb65e9f0606a2a2f2f1f2c5de108ff309bcdde463a","cdc00d56db5d60e7d3eb33c30c0f003adbe0c4a7"],["P196.Direct196Overflow.Prefix11011","lean",5258,"c286c63976e7f7109cc5e87fc1bdbfd634c9c94185dbd86b036533f5e2b6defe","085a86eff75bbd18807770be658814d3b741b576"],["P196.Direct196Overflow.Prefix11011","olean",181992,"399e6d65385a8823cb8c366773a8e793d54213feacead8b44dca9700b56fbbcd","5d4f15cea8aa032cdbb00a20335766627f4a8036"],["P196.Direct196Overflow.Prefix1011Fifth","lean",13464,"8ecb026fb62d7e18a27b13ddd53b264d38d7a8a36154a8c0268fe8444d3454c3","fe56b9aae5973708ab4af09008ea250e7e4fca87"],["P196.Direct196Overflow.Prefix1011Fifth","olean",687768,"a5b88e4d1f34e8e452ce60ddbdbbb9b74ecd302c0c1abb4d777b899e19cdb265","360b3884fe03f4660b4825b11ca5a1d0b24e34c3"],["P196.Direct196Overflow.Boundary","lean",4534,"eb8577105f4cc91bc890a1d917269413e0447b43473efdb18d8321c9d5cf8a42","adb61fec6fec5a9fcfb94dd483ba9e0bd8b100b5"],["P196.Direct196Overflow.Boundary","olean",147976,"7058f5c95198fe23d124991ce60fcb1efc079349158abdf2febbff47a3f5fa33","a21916948e0a6cdcb6bec4c0882e7df525ac62d1"],["P196.Direct196Overflow.Prefix10101SixthData","lean",39784,"f146aad8514564829b18bb6951c5f8111c4bc16bea11b832e5c4acc6e006635f","2103dccd8b22ce7adb7c0e82ef16f4b4e1782d83"],["P196.Direct196Overflow.Prefix10101SixthData","olean",1552528,"c3cca5775db795277dc0544dbb2a5ee0e13711bc24ed7a8b712ae643a185631c","33a871efa4bc1ddce14660290278e56098f209e0"],["P196.Direct196Overflow.Prefix10101SixthRows0","lean",1875,"1489f2b5dd04cd5d2c641c4403da4aeff0c9980e7ec9c2354a96f671def10258","4617461d210541bda3094e7dc586d5decc2b1453"],["P196.Direct196Overflow.Prefix10101SixthRows0","olean",42360,"af8124d147683cdbbc97beb3566db97ae71d1fc5dd4103f9f1bcc157aebe5d3a","5708d71f8c8e559c13e3c783e05cd350447dc360"],["P196.Direct196Overflow.Prefix10101SixthRows1","lean",1874,"12569c34f5233830d7c48153547ca271f0adfd60178b058f9187f6cf47c0eb7d","442d5d7b2930f9c7804d2822800bd53366f46db2"],["P196.Direct196Overflow.Prefix10101SixthRows1","olean",42224,"3fb85527fd4f003865be4ad40afde1e2375ca274adaed0ca4f95e3ccd5259477","f78f9ecc9adeb5c6a8fba8160dc9c42823720d75"],["P196.Direct196Overflow.Prefix10101SixthRows2","lean",1874,"396fdfd46f09b451333af82d6df3619555d1229555367fffe986bb03eb94c92a","3dc372dc09acd64384350977a64f7a0799687a9c"],["P196.Direct196Overflow.Prefix10101SixthRows2","olean",42360,"cbd6386b30c3e0b80b914813feb5314cc32b3ddbdc808a3959dbcac930caa23e","5dbbc2706512f0a35c0406f432a0d695ba749b30"],["P196.Direct196Overflow.Prefix10101SixthRows3","lean",1793,"4a82aa50c6fff9f523ff86d5b4c255917c5453d8dd98529904e4cf47cf9fa6fc","ddd7893f879d3d56fea525ec7cbc931c72c3928c"],["P196.Direct196Overflow.Prefix10101SixthRows3","olean",40936,"79ad460db50182acee30b47f380bdcabb96fabe1825e7372570d6adefaae8cbe","095855a18c33971bb259b3247c93bb4e5f41aee3"],["P196.Direct196Overflow.Prefix10101SixthShort","lean",1232,"80b592df68e1e6baf5aa995fd0e0d74a238da354f9ba3463b5d4432be610e513","0b084cae48937cab6b94138e7a53aaa48b44c8c9"],["P196.Direct196Overflow.Prefix10101SixthShort","olean",119720,"c0305807e20ad46ebb77379208bb3408bad67fe4613f7c71ffdb70c0434ad1ea","cfd34e1df65349534ca8ea7d744169826d618664"],["P196.Direct196Overflow.Prefix10101Sixth","lean",5122,"f8d8fbf626297b06c2d28308fe4c3a32338bc136e2a0792b37b2642ef5c9bd2e","28f39d78d849b526ea8fb17e7528b9cb2382a446"],["P196.Direct196Overflow.Prefix10101Sixth","olean",132976,"c3e54ad939958a5070d50eb00a8a3f6d4a755d3fd1ef668dc34301e453a90908","68c55c9be1ffc985e9f898c3a7c795f265ae1717"],["P196.Direct196Overflow.Prefix1100Sixth","lean",11152,"65c9592668fbc3db53be4b0cad95a700ac692d0f183cca4cbc655b70c9d0cf76","2a085a7e3511a3a5facc7bf6b83eb9a393201875"],["P196.Direct196Overflow.Prefix1100Sixth","olean",585464,"d1cca0ed11ac171fc85f568cd39467cde14b1b8ca3699d1d0dbdd53e2c855a65","4193055ab9d2ab98adda9e8e1bd9cff3a4235911"],["P196.Direct196Overflow.DigitBoundary","lean",3378,"bcb7c426d74c53221daad1ba979418e3401c8b1a13aef63da9eb8e24c631cbdc","79304b62939c62bab5aca62bac2b9c192f97aee6"],["P196.Direct196Overflow.DigitBoundary","olean",127560,"d6581143e2bbc07aa0932c0eb3eeb59fd7e236d7a7c1de96fa82afc4ec5bec72","0e96b3369f013d724386717b88d024d26cb001a2"],["P196.Direct196Overflow.SixthBoundary","lean",6150,"51a3a15c358d22c2a6951af7fc0d7d5540c838f53803a16f091e3780668a9f83","90ee5ee4743eaaaec8e2627df1a1d48e0d5a79a4"],["P196.Direct196Overflow.SixthBoundary","olean",151688,"02bc254caf7f30e4a21e09df5807c820fe161688118fc1db8dfc3cad7b70a7c1","30122300876f76b8603628b938ab5294e1744b16"],["P196.Direct196Overflow.Prefix101001SeventhData","lean",163441,"0129a4e7d2e91b3b48960e821328484b04e40910f49450ab7c764873ec31337e","d8c0c4c0531ff03ef67228712110a075794d4de0"],["P196.Direct196Overflow.Prefix101001SeventhData","olean",5903240,"0cd3499ddc40466f591e542fcbbe5037a5e9916700c7925c9c44415a4cafc43b","58bcd01aea9cf299168489856fee686add455ac4"],["P196.Direct196Overflow.Prefix101001SeventhRows0","lean",1898,"a0671895388759ca3e1dcbd382fe50db0304967c70558d8bb2c3ff98d1613d27","54f9178add19c4d6a912ca3739c15c6b4ba7c205"],["P196.Direct196Overflow.Prefix101001SeventhRows0","olean",42368,"25921bcb9dfc0a6ba044191093b256ca2bd01d0cd7ab5d39deff0ccd546bca65","65f2b004141bb2cc0be8db883c0191c6da8d144a"],["P196.Direct196Overflow.Prefix101001SeventhRows1","lean",1897,"95535e3117e1aec68c38e4d30c8b4db847b8f3112e01ecac29aaf424f822be0a","5e0beadac0e986a293f98d26194093a6787cd423"],["P196.Direct196Overflow.Prefix101001SeventhRows1","olean",42232,"1f07091ad022f1921379805267c08f0233862ed24b516b8047c5b98199c49063","a19c0023e488e5eb193fb3329b766e7e5ae0ca02"],["P196.Direct196Overflow.Prefix101001SeventhRows2","lean",1897,"971b96dad2bb7774d888f546169fec817c6dade380e43207840b8692a4054140","d30128edc58eab72312ae0125ee74b2add4b5792"],["P196.Direct196Overflow.Prefix101001SeventhRows2","olean",42096,"6cfede0565f4862c0905f568699e82104ca507ee2244c141bc42648173ef278e","4b8ab76bcc59fcb8f172cd304e61fec5289ca10f"],["P196.Direct196Overflow.Prefix101001SeventhRows3","lean",1897,"a2b2292bee8625d2b3b4ad903e748c297caa6eb3d08516456ddf99964330d350","a89eaf32005c16ef30a5196c857456586fd8671a"],["P196.Direct196Overflow.Prefix101001SeventhRows3","olean",42232,"30041253b5c4595f3f0782775f3824517a914437dfe6a08b42361973c1cfdc87","fc7ef683ce06caf4778626199b55095fd32b5e82"],["P196.Direct196Overflow.Prefix101001SeventhRows4","lean",1897,"124a244ff698f4224829826fbe43fc079a4bea2dcf9ad5ddb1649f90f46d0deb","441a6fd6f1d1250f4d7219bf944ca132ae8da73d"],["P196.Direct196Overflow.Prefix101001SeventhRows4","olean",42368,"150dd40cf31401b8ec3fc9922097ace3501422d0ed8c625b7ee0e2a9b9de029b","7369b7206262817b67a4bfe0ee16f9d0077ed3e5"],["P196.Direct196Overflow.Prefix101001SeventhRows5","lean",1897,"2f46921642037614be07732b3a7451fc6aaeced509f8c6984102a2de89fbc7a6","aaa3ddc1a213620155a297549013450f201bab51"],["P196.Direct196Overflow.Prefix101001SeventhRows5","olean",42368,"b921b9b8d17d68eddc0addcf6c4d4ca41d187961559a6ef999b093f458892ad7","553690852c5292830784a1d1611d39394509b193"],["P196.Direct196Overflow.Prefix101001SeventhRows6","lean",1899,"a97052e2b927714d7a7895be98714255ed5273d98c953ef1a7a927921556253c","8f1268138e2386547d9516b6b16b4ded6f1af7a9"],["P196.Direct196Overflow.Prefix101001SeventhRows6","olean",42504,"98128482dcf38058c7616a05b03ba28410372c8c8cdc7ba90a72ccddeeb310e6","064ee08daac907fb3aa01ce21f416f0fbf9347c7"],["P196.Direct196Overflow.Prefix101001SeventhRows7","lean",1898,"4ed9be44d9d284838ca39e5df9176f8691dfea092aa178b0d8104414adfb6307","35e7ea70c8e25a814fcb0454cd20a1c051dc9755"],["P196.Direct196Overflow.Prefix101001SeventhRows7","olean",42504,"f21722f2f119e545adf144500f9ccb3ac5b4a2dff613e1bc58ab663d2aaefc12","ca182651a9b00e26f47a1b5a4f0a6a1327dbecf0"],["P196.Direct196Overflow.Prefix101001SeventhRows8","lean",1899,"9caa591eee11cdd962e0f77e964fbea8bd0219cdd0dd2c692c93ec04b1e2f6fa","df10b2aa1cb600d2aaf8091dd9cd04504124007b"],["P196.Direct196Overflow.Prefix101001SeventhRows8","olean",42504,"fdef1e141e4fcff9510510b9a746f6f6f0365473753b11ada8ff32c3ea1d5c78","c00a0fee644fb89503b0bcc79ca3cf92f637134c"],["P196.Direct196Overflow.Prefix101001SeventhRows9","lean",1898,"aed3850dce41c79bab21f7ca679fb99c7389ed6476986ba3272fbf3076d9156e","4f16e3460b68a51af270c24393840d2d68c01a5d"],["P196.Direct196Overflow.Prefix101001SeventhRows9","olean",42368,"e326a5f0d993035c2d0a5b77c2e918b611a63341ff9732fae11fc5917d87113a","bd0eac002f622234271514d04d58b133549afbf2"],["P196.Direct196Overflow.Prefix101001SeventhRows10","lean",1897,"3a85bb98e4853fedd07d486a5e25c4aa54314cddb297557fd77c615acb31ff5e","c044206599adbc82bd5c090bbc78c873e851a3bf"],["P196.Direct196Overflow.Prefix101001SeventhRows10","olean",42640,"b3104fc7ecfb53b1eb0374b0dd9c9602c060c48c8f6d722488b41a828e6360a8","0ce68c5f8e22fb58c072b009609e35d0dfd81fd3"],["P196.Direct196Overflow.Prefix101001SeventhRows11","lean",1897,"f3b1d9d7f961e80aa44104dac702c33474a84f29657aa0148f6f4fb465d51a25","861e9a9d3c38ae0197330e7d1c0e20b599f70588"],["P196.Direct196Overflow.Prefix101001SeventhRows11","olean",42232,"a07ca802870baeb086147378e3b10ba1678f0d912f68b1864906f8253431c8ca","897c99bd665260ac2326f3ee86881990f36e854e"],["P196.Direct196Overflow.Prefix101001SeventhRows12","lean",1897,"68350686d264f6eb813c2e92db7a4f1515783e75b79cf81e8c840c3b63118edf","57e6940b275fe45b7854f3a7550e50fa9962d7e9"],["P196.Direct196Overflow.Prefix101001SeventhRows12","olean",42232,"b9dbd9e3b61b331f179a459b78d8f9919b9b6fba58b509bd5da6bf5615394630","e3dcc667e7e87a9edd6e8faf8d716bbb5d22eae7"],["P196.Direct196Overflow.Prefix101001SeventhRows13","lean",1897,"981490d8aefa1309dd2efb1d62bca70fb04145c298c2c710f482f21a73433b47","24740479aa1ed1c431d73cd6e68c5f9b1da14545"],["P196.Direct196Overflow.Prefix101001SeventhRows13","olean",42232,"eb270a2414dda5dee21221300cbb41fefa842308aead77e7645f683566bbde90","32435c7e8baca5a45b4122e73eefd8d04b3570b7"],["P196.Direct196Overflow.Prefix101001SeventhRows14","lean",1897,"e04ce321d31cb5c18938160bd4f5765cbe66061913fe614d58c6647871aef959","f677af1c543e8093a8ae54e24f34cd9cea2374ba"],["P196.Direct196Overflow.Prefix101001SeventhRows14","olean",42232,"f90e636522e8342071a826a56d12b838f7b2f8bf9157512a501ebcd297d729c5","0c06758b917385be18b20e6f0752f3572a08cc00"],["P196.Direct196Overflow.Prefix101001SeventhRows15","lean",1815,"4d47bea394ee0779a4c08f8ca348eac00c7c854e4ba83381db73e1af4af3489a","fd7ab0f27a72e99a130c2c75d426df87c316f50a"],["P196.Direct196Overflow.Prefix101001SeventhRows15","olean",40944,"49d58b9b6ca67bc8a297c18a7991c46121e4b151fedf66dd905da56a58280cd6","3568db51785aa377b21ae5773e9fe18dfd00c057"],["P196.Direct196Overflow.Prefix101001SeventhShortBase","lean",1201,"892913c2723bed9800538ad4bbc456b0ccffb54040635a4a13f2872c0e5ad701","9138e08599866d645b920bcc5d8691b69919e1ff"],["P196.Direct196Overflow.Prefix101001SeventhShortBase","olean",62912,"509866372ac480dff342a6821a407d9dde5a4623e4c500594fc945e390c0918b","2c0569f8ff795f5a2eec1af32adc1f369a3e78a7"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices0","lean",692,"c98993394eddd3ba130c394e7ea8fbb18498656f48a89de9c791fc6ec267a356","81426a42290bd0b61bf629087f2e2942df26e212"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices0","olean",25448,"3866f2d60c8649d291a353f3168697fd56f7cd048e90c3d7a3f5399dd268872d","c938ed02b8bcac64074c0004388ddd3e42fe52cc"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices1","lean",692,"27ba73250b7f77ef3c7c7239c2f4ad98d246ea6c1da0a4ddebbade36d7a68105","0f0ba6324a8032f54b94c06f60f1630c854504ed"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices1","olean",25448,"18a28b674abb9e4910e5cab535d67d72a6e156387cf2d5c3db9d0ce6914d976c","bc55e7683a641f705bafffb1db89d5f0f6d38c88"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices2","lean",692,"9e22d75862bd7656e3f76b9ecb05ad8d5855dfe3abf4a3c4ba317987f97f49af","da65982f94dc3be58ef06b623e4a8dfa2b109f8d"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices2","olean",25312,"8f58deefcfaf316571517c01e44aecdfb0023ad74cce17f730dad66b42f74711","da0ed3d2bd7beb989c6b3e72e56f5cbe64836f41"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices3","lean",692,"d6038862f2eefd477de990e9cfc0483d8d4b69a25f319205e97c8e4fb9f637f3","9cbd89568d2bb54a23d7c75aaab3865436ec162b"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices3","olean",25312,"6e6a54ab4d32e701628e02d3771e2027e9b35bdfa61d3c4bb58e33bb7d60a54a","cdd4159e0f9ec0085d3130d8860709fd8c4b3c54"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices4","lean",692,"cf9d5880aaebf1ce5627796bec72ba28e2e21eb8d45caea88193a58a8d2eef2e","4a7b213a42c3ac96f838be4dc5af8ed97dee41cb"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices4","olean",25448,"15bcafa0aba68ce11f48c36464e7d5c9f8b83b1b72aa465e2060a30bf4416fec","06b8cddb01e35213c0feedc90e27f4516690138e"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices5","lean",696,"e4f2a8aaacbf426f9ded48327922178d2f9fd057198c17e186d2d2e44b824e08","4520ab69903d8b6fc06359f393213ce991f1da86"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices5","olean",25448,"76e5a093be55c08688dd09f98ad4b7232cd71b37bc1f10ecac172aabea27cfca","c07ce4ecb7e158c200e4ceff0399c1ba3284a14b"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices6","lean",696,"46aebe71b1a629e250565d18b29ce66e19a19f4910028201a47df21e4d866318","349ff1a890b885a473247edd34960a90ab44c9f5"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices6","olean",25448,"6d69e11c7cd80cba1c9d156562ed8cf9fe4f42eecbf25d5e4c3e8994a9ea4271","93aa4fbc1ce7bb5fc318000bb8d93228f0d91273"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices7","lean",696,"e2683282eb9307510e8afe696e446dc9a59fd8054717872411f870cd571bcca4","589913ffb5898462bc38739478040a1c2102c1c1"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices7","olean",25448,"5cb30f1066ebfcb73beddb4a7e40dd7b5291d8247f66f68dc2c2dc4c30fbbc3a","e645585b5441692c0439cfcb2dad02b3da500e27"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices8","lean",696,"3015c0dfa38d79040e11834341155d4d2dd94ece5a9397b349f37ce7009ab3df","1def75d3b87ef587ab4d4b499df158f41565761d"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices8","olean",25448,"7245abf739ecc9d7cfaa45dd4269726d0e6eac3acdb15113c8714481c50b4f5f","461e82a5544ec3792447d02178a3173876bd3ed7"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices9","lean",512,"6e284b79534ceca32f89c5152ffa9fd174b9f60e4d1f78f03727a01d38b90f45","2f6454f3160dca2f1a639b752e13d71a2c878856"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices9","olean",22960,"bd93fb1d64be755da77e61e7303fcec1310fbab4d39b09d67014e39beda1ccb0","c75d76380fd02af4c4a85917e9d3b0105ffa7011"],["P196.Direct196Overflow.Prefix101001SeventhShort","lean",3618,"c45d72f7cc6944320cdf120503832e0fd0e95e203adfd15788b3985c0446e6bc","675af33f6dff2022fb150e06c6fe7ace47c42b56"],["P196.Direct196Overflow.Prefix101001SeventhShort","olean",590040,"3b313ca466c825da64e30641f59b1fa6a971745157ceb1f33fc5b47222df94de","8780b120cb959766128f99b2483e28fc8e2c654c"],["P196.Direct196Overflow.Prefix101001Seventh","lean",9863,"24d23afa9b711ec019bf1d94347c7f4058f2b53c05b875466c140d255d986773","f153da84613ced7e3770a90af4d54efcca61802e"],["P196.Direct196Overflow.Prefix101001Seventh","olean",234880,"df96bccaf3c75ed138121c4e8b954165958a866a737e368df7fb1eaba7c68827","8da059af01f6e80adaf5035225f0c10dac5d2422"],["P196.Direct196Overflow.SeventhBoundary","lean",5647,"eb486257c20d39ac70b4642f61ec94f57a93c4b8a403137257bc9482fa8a8967","845942ebadc3e09a5fad2156a8b59e3ef6332e40"],["P196.Direct196Overflow.SeventhBoundary","olean",175544,"c2ddf29d6c2a9fd08524950a71e5d36c4957cf3f502ca6745e9dc32810895ec8","178ab4004c487d8204fddfae3413816d3d26f41b"],["P196.Direct196Overflow.ZeroGapCoverage","lean",7746,"560f46f31647c6df431dd102770a66483c14a2a2c87738542318311447586fe0","c46b7fcf083f4211a94258cd1437dc638d50d4e0"],["P196.Direct196Overflow.ZeroGapCoverage","olean",695512,"98c6e60618e247fa221520ef54f9ec3d789737c87926ad94f297960e596415f7","3693e7e7e094c4accf7a95d58f84ca7f875f98f3"],["P196.Direct196Overflow.ZeroGap196","lean",4148,"69df3f087b1c8a5483666b84e4fca31d2e1a48568d567e4eee6f082e5152bfe7","489bd194b7c1a1a2c2714ff1032248ce1986a3fd"],["P196.Direct196Overflow.ZeroGap196","olean",217648,"343656bc7d8edbf62c4203ff5dd72bde6754c3f72d6a7abb94d23d825f79b8a5","c4ea9947bd0f9d34c7ad04dd657a172b74f6ee21"],["P196.Direct196Overflow.ZeroGapBImageWidth","lean",3825,"e0504be525eb7a28ec455714ff46ef95e624d98d4e20594f832c415a64b5d7e7","f07ed0697c495098bf93e8e92252591f32b4f2da"],["P196.Direct196Overflow.ZeroGapBImageWidth","olean",240080,"ec7b4ff67151b33e790b0966736e3fdcfad40295ae5432ed63bd85730da75d69","0f9082f2b4ab6181f41862023925cd28b2d6f2ba"],["P196.Direct196Overflow.ZeroGap196Strong","lean",4915,"3a730006baf93f7f1340348baec1af14f88834357a719cb19699633b296e177c","5503f29dbed759705e966c45db32c060f1ab0415"],["P196.Direct196Overflow.ZeroGap196Strong","olean",248160,"63f363eed2f1117df458bcf58f4f193711085bfcfd0a1b51c20e5f5ce4b0f8a9","d50db03b712613915902fb9261958dbc76e1c935"],["P196.Direct196Overflow.ZeroGapASecond","lean",4466,"2440ce8fc2b39d26be4d821b38b34f86f94ca1e10c2c512e68bfb567843bc6cd","a3d206e444ce5e8ae16aa7a206d46fb4bbf0e755"],["P196.Direct196Overflow.ZeroGapASecond","olean",478912,"eee8b5af9b787395ccbd4fb2b4e956baa21a0539b0ea00639c4b026b9aa965d3","2ad24c89b3b1e9fddcb79d5934bc5e817997f5f2"],["P196.Direct196Overflow.ZeroGapASecondActual","lean",6941,"277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8","0627fd8413ed702cf77112898a4be969d1be6e7b"],["P196.Direct196Overflow.ZeroGapASecondActual","olean",488640,"9b190849a7eecda3514114915270bb1458f9e4d25e2f63eca1173aa66d6e23e0","fd70b7a7aa06cee657160275f03a67315b70c8e0"],["P196.Actual196BSecondNongrowingElevenAncestryCore","lean",4335,"7c6a4ec246d6ec352ed5c6ccbe8b39b62fb04ccde3eceadacea98d4d9e144d55","c6b4bb792316ed15672e7df10d2262631a842ff1"],["P196.Actual196BSecondNongrowingElevenAncestryCore","olean",299856,"82a9c6217eac00b101e62a3030e32f517a16da23fce4a5a3498f3541ba11c29f","61921936c27b2a16dfebecf7eb9d02d3d70661c6"],["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","lean",10454,"b362aecd937e4e0a7ff0ef7f4515410608308f394e356c2b5672cdd7c2506167","b074a509c085e951b92e16d328cd078e86df54cb"],["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","olean",1229224,"3be63747c0d0d837fc088b9c567e4454b248a01b3ea9e472303babe3d0f25c88","752f32150cbeb521015ee432f8ced1e594b067e0"],["P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness","lean",7614,"6617b12891fa3c32c9881497d0fc64f34423eb49e2d810d157da3f54f1719fe9","712f5034370d4aa45ecdaa613e20390ced9992e4"],["P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness","olean",960072,"8f1508e05d527aab38decf6ed348728174fb7673fa74b807aaae614a9b4c381b","70edbcd7b8aa9fe98fa2eb2fe03064f210ee464f"],["P196.Actual196BSecondNongrowingRootOneLowReturnObstruction","lean",12726,"4f0ed3a1c9fe9318aaafcbd24b105fe0eccea18b6af6248143112933ce395924","d3200fc1fea2c0ca59fbb3d8e0749a479959ea12"],["P196.Actual196BSecondNongrowingRootOneLowReturnObstruction","olean",1072848,"950c69d6335321ba82683094f2c881830145b1fd8a23ce29dbdc639df2d227db","92742476bbd4a8f21bd40543cafc18b31bbe10c3"],["P196.Actual196BSecondNongrowingRootOneThreeStepMode","lean",13774,"b19616f8ad248913093e0159fd0837fdaab15e4b0bda5192e534efd0ec28f416","46267d7e21d8da8b82b68ba4655c30d03528322e"],["P196.Actual196BSecondNongrowingRootOneThreeStepMode","olean",1195968,"03b6836484317f5eb373e809b25330b292361eabde033c6182a520d54eda4d40","f61752d77e1fa16072c99005044db50729f99832"],["P196.Actual196BSecondNongrowingRootOneLowFourStepMode","lean",13168,"e8679eddf10c208f3ff220dc773a5a6abe805e12595e34eb092480bd73dc4a3d","710c670e9801aca1de8fbd1b0980676cd495e54e"],["P196.Actual196BSecondNongrowingRootOneLowFourStepMode","olean",1126112,"79c86cd6b0982f0687d80505781cbf341825f0b794359ba78adb3ddb27f6b949","d61a8302f09f8307e8e62cd10001c395f679dbc9"],["P196.Actual196FourteenSourceEighteenBranch","lean",10480,"fe58cec84848d4367af40f3160d59e2bb4e6d29e3c57d29beee6dae461814bf0","bf2bf77f938971f4b9025e7a2d661439b103c013"],["P196.Actual196FourteenSourceEighteenBranch","olean",981704,"224fbc9c546e96fbb6595d6cba6b4b2a7a70a2ebb6aaeb8d2dd1baa5b2102b86","4e12701db4715f3430b1a3ab7d5022b3adfda460"],["P196.Actual196FourteenSourceEighteenModes","lean",24977,"e8fe5cf1d06097a9f92e6740b94fc46b1d3ea46c2a963f57b33d762e3a40219d","06431b802dac784cb73ce9f89df65cac13836f4d"],["P196.Actual196FourteenSourceEighteenModes","olean",2410744,"1a8eb5139a03b99218d15e735346b94b481f83a6228290a39db2342a169a5947","16fd6239a5d11e4670ae30a89fb54a83299adbd1"],["P196.Actual196FourteenSourceEighteenRestriction","lean",29450,"3495cdb46dc572f5ee6ae48eab5ba353c8d326f0938c90733707abc1e85d3bb6","52d3a5e6f97e6949db45bbb9921db6dd04dae1ed"],["P196.Actual196FourteenSourceEighteenRestriction","olean",1818800,"c2504b0f9d8dfefdb248ed00e1ce8cd2bf170c99f23edc2d52235e9cd7976d5e","76cfe979bd7405c2fcca7c5fe95593229651ca57"],["P196.Actual196FourteenSourceEighteenZeroRestriction","lean",34808,"d8863b4deb3931e8cf984e32629923d1832c600aa0de411cec51de03f9e00a79","1d4729f3d6b267097a3ee757e03eaf9bd70bc546"],["P196.Actual196FourteenSourceEighteenZeroRestriction","olean",2896408,"b3df183c56123aa5d443cfd65dd07b2995e79bbe70a964fe69245dc6caf03324","87eb63a63a91006ad4ac0f99f8c25f80f80b13ed"],["P196.Actual196BSecondNongrowingRootOneLowFourthRowShape","lean",6081,"2bc4651964af9ca5948de1a1fbb93886c5e2652c477d04684186cf4fe91cb14f","af317a2d9799fece981211eabb9e7da91ec21e9d"],["P196.Actual196BSecondNongrowingRootOneLowFourthRowShape","olean",481072,"b933d95d2d49fd6dd10c68a05fa0cb966dca71917091dda3a6169db58a07c5d9","ca596727dc42bf4214dd0c6f157582982c279484"],["P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow","lean",12894,"50eb7acd3b6f79e88e9bb51d0d90b0b2cff6062f06c3bfb2bb3c604ab4bee58f","d555648d57528c5b89e5f6180a7aee4f775e2ce8"],["P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow","olean",1363640,"04eeb5de442a6748474e5e3555f5e4bf492990441173ccbb7917b2055fa36e21","6057cdc4af06afb565b8c2d954003a0028f3854e"],["P196.Actual196BSecondNongrowingRootOneLowFifthContinuation","lean",18961,"ae4c478d46572512f3f968c2aa0178b5bd28a1c25006ae8ab5c898caa46e6c35","cf1969c90b6985525698ef5e71dd1ca4bea59c8c"],["P196.Actual196BSecondNongrowingRootOneLowFifthContinuation","olean",1380384,"617cc9509b26a5a26f3a5f679c27548489c47ec852dfa70611c10512a3585763","09a8a9b72da4efad047daad3d0206cfa1ec48f28"],["P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort","lean",7217,"30919331e505563eb66d62e20d0426f5c8a1b57818274ccdf29134e94ae17e85","7b73cfb8088b7985b3c3c164f7a9f712a595bea3"],["P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort","olean",560720,"40c0a6eb2851ecfc13fb95022cba4f5dc8c57f3c7542bb973dbcb20781920e23","8d8e68b942b94b06c7afeebc8529628609603f12"],["P196.Actual196FourteenSourceNineReturnSlice01","lean",21587,"4117970c7ab686cc0785e7e9ca46dbf5132c4192fdf6e01c8c6557648007ec0b","32676df3481076f8e3f11f38a98de0791e71511c"],["P196.Actual196FourteenSourceNineReturnSlice01","olean",1274752,"fed505372123155ba8884f5d685945802e73c410aba81a98d20998c1850eedfd","dee7280d008269b056b6a941b5ea1f2269d94bac"],["P196.Actual196FourteenSourceNineReturnSlice02","lean",19684,"55cba9e2ce492d04a99bc0f00d399f22618343677b50772667329301cdfd7cdd","64bbdd4533434957a5d43a76f544ed9daddacbb3"],["P196.Actual196FourteenSourceNineReturnSlice02","olean",1014576,"7ae266911e94d062e53d9bd380203ad0258a642ca00a71aa9ad78c7ef143f39e","71313752376c91a6b0ed7811e102ea56a237bfa1"],["P196.Actual196FourteenSourceNineReturnSlice03","lean",20323,"40f7e4c5b646d504faed9e8802aace8a3e837cc5f3aaa5cb227d829e6421f91e","bf6ea72174ebcf444e78c7c3650fa047d792c54d"],["P196.Actual196FourteenSourceNineReturnSlice03","olean",1313056,"4b00c642d8c64071fef391c3232de9373d96ea3a6c1b5cca199920847207cff7","2eb992d5faf385ae5e30a44df02f89a4dd417021"],["P196.Actual196FourteenSourceNineReturnSlice04","lean",19383,"54296589535b36cd2c32f01bfbe196447c5cdda1d0f292a738ed62de97d9c7b6","5a255b193fb8c5c16af73441f04a151844c13f15"],["P196.Actual196FourteenSourceNineReturnSlice04","olean",1465624,"c02eb9c970419f871370c8f75e0181856e4df02c493f92bbfa3ce6528b6f7978","69c6810d44d12db659ac0b64aa4bc5710a63e6a2"],["P196.Actual196FourteenSourceNineReturnSlice05","lean",19698,"da9f9e4b7dac0c818dae1bdaab0353ddf7b42fc6be00471a35be60f1de014afc","8d8d557958d24134f4f81794039e78aa48672d59"],["P196.Actual196FourteenSourceNineReturnSlice05","olean",1435256,"861041c0b1746a83acc9732a1beaf8b4337d65348a41816f941a0413030ca914","280ee4e2a122eb9519a57305259d97b12520b6d4"],["P196.Actual196FourteenSourceNineReturnSlice06","lean",18470,"e5e7430711fdc1b64e6436fbcfa9730f07ffc51c3ce06029b972929c96c338cb","f8bf561deb36a6f33bef112afcf482007a3b15d2"],["P196.Actual196FourteenSourceNineReturnSlice06","olean",1054240,"191e7d1bf94093c1ebc3a9ed0a014763f0375e0bc19bae6ed127c4998176810f","a9707f4a7a53ebf7642eda8a1e7b73c049c06427"],["P196.Actual196FourteenSourceNineReturnSlice07","lean",19138,"5943f0de6623ea9a1ac8b7253a49bade7d209c8dc7d3e78ea23ff6cd1636455b","4454e894f875e08e709939e45b5eb3efc4da2276"],["P196.Actual196FourteenSourceNineReturnSlice07","olean",1641256,"e299464c433456dc641e08a460b142396d3a05fcc4ca1b97ebf379af0fbcf4a8","13511365a73b31e0f60261cd3869ccdc6341c701"],["P196.Actual196FourteenSourceNineReturnSlice08","lean",14624,"979f0612c2be3538806e5a7fd07ec91c5d0b21cebb07a27a68bd30b639797db2","07935af087cda99459f9b62084bf0a972f8f8c7e"],["P196.Actual196FourteenSourceNineReturnSlice08","olean",1019920,"a107af91878e5098f49d98d2521409bc9bb6974f0f7416a27353a3435f207a56","38c59c4033fb85faf12e886b9e8b889acdde0c08"],["P196.Actual196FourteenSourceEighteenZeroReturnStructure","lean",12831,"adcf077d27171700115971c97e7fa6a23a0afcaf8a351893952d00a18a8df147","618e22904cdfe5b1c7b977622368ec87ecc10c6d"],["P196.Actual196FourteenSourceEighteenZeroReturnStructure","olean",890512,"60661975a440a5afd618e371c476c0048790363ff4ac48dabcb3a91976372a01","306e4841b9ec80806382e1b4e3bb1debf07333ab"],["P196.Actual196FourteenSourceEighteenZeroReturnSourceForms","lean",14136,"aba2d50295d951607bc8f6037a2c9416f647b51ccb3ff93045e59b98097a7671","c59a81d0e594c2fb18c9b30c5915c3b51dfef181"],["P196.Actual196FourteenSourceEighteenZeroReturnSourceForms","olean",2218960,"0929ac5c2f6150dabc64753c5347845c5b9c748507448a2611ce89cece662a0c","1c5a5aaa3d57eb5758e252bbb0a8d37264af6e83"],["P196.Actual196FourteenSourceEighteenZeroReturnObstructions","lean",9835,"83c6ab4ee8579d1b05df025a41b13254a1aca88af021a25b7639decbf217baf7","aa178bcb64d5e587ab79e8252a01024e76a17812"],["P196.Actual196FourteenSourceEighteenZeroReturnObstructions","olean",988608,"f361361d8f9e1bc38457395fa3f43f587e5edccd73fafac8cd298364fedbfdfb","7c9cbe548985d4ef34058be4745621ebf132935a"],["P196.Actual196FourteenSourceEighteenZeroReturn","lean",16125,"30894d193c0a1c98171762a040445a99f7d0ecfaf153380d77b9e1631769fe92","6c1032c0e691c2d3192a95e7e85767ab700068b5"],["P196.Actual196FourteenSourceEighteenZeroReturn","olean",1556032,"6ae5d976d23eba73e5074afe71a953958ae833f422fbb0bc478cc16ee0e718ea","357a9dba68878a625182943bd0a590c16785a08e"],["P196.Actual196TwoFourteenOuterAncestry","lean",19793,"9d969ee9738fa67e2b3dfd97ab71e18e7c0eb03bbe81ecb824072386ecab62ec","0519302b2e3985227d3747e9f570c7680c7b1a7d"],["P196.Actual196TwoFourteenOuterAncestry","olean",3414512,"a3b2ace354c50b6afc9957ee7ab46c7e490e37afbe74e5ed301922f8d8d8f8f0","f3e78460fddfe0ab9e760c900dce25fd2c899c00"],["P196.Actual196TwoFourteenOuterFirstRows","lean",17070,"1d25e9fc4f4ea5b05c0f13fcb02dff9907445cb6ac90d9c5808e51d03555972e","548575a4c343217174f34d8cf4f109daeffe7618"],["P196.Actual196TwoFourteenOuterFirstRows","olean",1188288,"2f91155b85c11bc7a798d78b62847d6fef4951a7e0343cf1c96fdeded35334a5","cdec39c2091d1da16a312a0d5a620b2faa617e3e"],["P196.Actual196TwoFourteenOuterMiddleRows","lean",19815,"887633b24dbfc4453bfbcd2a3ca874b4e9b35d20ac6a323fda66acfe166d4939","857e5ee638bda6634454cb8276769d4abd508307"],["P196.Actual196TwoFourteenOuterMiddleRows","olean",1243264,"31b2f5b22981065de3ad258473b44d39dd5826dbd9f84387b239a44f0ab4b9f8","9288b96e978e2ff805953ef5a9d27a5b439722bb"],["P196.Actual196TwoFourteenOuterGrowingRows","lean",13517,"b658a8f80cad766373e87a6e08638ede5629aac3e0da51bd6d810efd4648caa6","b9284a5eeba03516e831f9f4641e81fa5302c92f"],["P196.Actual196TwoFourteenOuterGrowingRows","olean",882880,"bb0a6b04bcc2170b33809658a6a7dfccadf827e4ea517e57210f7090a58e8014","321493fcdb698f3f028cae34c2df9160566043e1"],["P196.Actual196TwoFourteenOuterLastRows","lean",28752,"d82418ebf168121c09920a689ba4c2507947d317924c152cc9e5215382571245","27b8fa5d0090322b41e351a0d055b2afc634cd71"],["P196.Actual196TwoFourteenOuterLastRows","olean",2131056,"624977b8815d83cf301b7d721591f59d54b3d68eee7a687bd85e2e84e26edc0d","6fc27183072f1e834bf6f6337b0029f1e21d3a16"],["P196.Actual196FourteenSourceEighteenOneNongrowing","lean",24278,"1b0d20cda25663093275170ed4a8ecb0721b2a774b9ff9ce74f781d47c2406cd","2d834bf813cbad17f23c2956366af5fed82485e2"],["P196.Actual196FourteenSourceEighteenOneNongrowing","olean",2225208,"06244ad7734f43bd863eb23ac083e72e40636b51e3f3169a9e00d1e1ded87527","dcb64d3781a7aca8875013572bdcd0d8175493fe"],["P196.Actual196FourteenSourceEighteenNongrowingReturn","lean",5692,"418af76d44c57af84551b12681230e5d2af12104978d5f58cffb68af5f15e16c","c4b2640029ad450b6ffa609850dd1cd54b7fea95"],["P196.Actual196FourteenSourceEighteenNongrowingReturn","olean",948000,"6289a1078085cc8dcbe0accfc2214cc74f93f1c7ee0c90a5c26536a264ede431","26140969167ef768965780f91de7034879601891"],["P196.Actual196TwoFourteenEighteenDescent","lean",4541,"7571870dd0692862084884ba39fd7e4c9d682e78e080780b13fec9436bbc0dcd","104085e97f3a4c02c71617ead94e051d182c7bc5"],["P196.Actual196TwoFourteenEighteenDescent","olean",218664,"0e003d077d007001a11f5b6a902582f0f10324b0a737e3ef4162b522ecbcf13d","a065a8c9cc5c6da14a2587a21592d0a7678ed9b9"],["P196.Actual196TwoFourteenOuterDescent","lean",10270,"38435d05d2283ed44bbad4be5d2a2d16ab867cf73fa143e99b0d78c7c61d96bf","581de53c6d7d9085e7164ce32369a35407fa812f"],["P196.Actual196TwoFourteenOuterDescent","olean",1234056,"e47f31ba1caea31ca002da6cc2bfea886516cc56b986711dfe20008a3513ede4","4e79ba3059dc5a387fa3aeb97fb8ae705759ebfb"],["P196.Actual196TwoFourteenOuterResiduals","lean",2929,"e8bed7fb750070a8b525a16241f64775e8eac19d4a6e0f8250bf2977633f6134","d2441df1dc94bc39b7db8f43851075615dd51cba"],["P196.Actual196TwoFourteenOuterResiduals","olean",320960,"bf84c25c3f59691f339373910fa2886cf644ee30d85d4371f6d2b48da80de82f","b1dacaecd1e27cbccd988baed78fdcf82c8090d0"],["P196.Actual196TwoFourteenPZeroPrehistory","lean",4287,"1dbb691177d791e96ba7da1471cef6b1c91465d5baeb7b143c3147cb1c7cfe5b","ebd3cd17ad25335c626f8a84ab8c4aa2b4130ff1"],["P196.Actual196TwoFourteenPZeroPrehistory","olean",939456,"9bd24784f61aaebf26a005826ea63e510ae169b424a610dd95dabfef79110b21","ad610837bd6908bb02bb00d4d940844ac9e699a4"],["P196.Actual196TwoFourteenPZeroAOneObstruction","lean",23437,"4b9bbceb8da9ab3dbdb738a0efca26ae86a28ef951bc5b08a9cb1a3c9a2b102f","e024e5ebadfdafbfa1486ea519e2a68a194e1871"],["P196.Actual196TwoFourteenPZeroAOneObstruction","olean",2301472,"1a356e9d87785d8e02b8f9a5e86c799fdd8b697e36dd5faa7f020f617e29fa57","7031f970cdbfc5349f61fd5a65bd691f60f33ca9"],["P196.Direct196Overflow.BThreeFourNineReturn","lean",26305,"6abdbf19d4a3a3207cc3da67f1edf38a7823492126367a20383d681e347b9da6","922054d0358340b9b2d06ab694ef200e05b8e784"],["P196.Direct196Overflow.BThreeFourNineReturn","olean",2204200,"322c338efba74a8d01ffe02b2636919c078287b99dd7a2f7e67107b8b43fa96b","8f524d8e96f96b75288f42be4bc415394fc4e455"],["P196.Agent107FoldedTransducer.Agent107TransducerDefs","lean",3209,"2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014","7742b0b922e0e2de96fa9fba46253f11d211bac2"],["P196.Agent107FoldedTransducer.Agent107TransducerDefs","olean",360240,"b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878","9fbc6057e834119daa7e89f4c6dfc5c60e35da1b"],["P196.Direct196Overflow.BTenEighteenZeroNineReturn","lean",27897,"335b007c7ba66c7ea54e35bcb54a749051f59cd40351950b3c64807b0af50b56","2ef975fe4901cfb07027919377b52c6011d4bfca"],["P196.Direct196Overflow.BTenEighteenZeroNineReturn","olean",2291496,"9270594c695aa513d11ed5b8c506e18787374a1a3baafdea8f42057c09bb8958","b843db142101d6e41abf4b754c53925cdf8f52e9"],["P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","lean",11163,"c85323a84fae0f427df945076e95668e55901bbdb740be9a461bba86b924ac96","620d88ba610cbc9ce9764e01052c09cf6321a314"],["P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","olean",590160,"25c3961e82497f261ff32e3714eccd6870bb5a03f2cd77d8f65ab8bbea606a62","6b69c17bdd371268f97682a08db0802df10fbadd"],["P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","lean",3700,"e66e4e7a630bc1c04b75a97d46e5d2015cda7763109ef114f685743d0bd9a699","6fa560c3a352be635de2120f401c02814e53c0a3"],["P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","olean",133256,"aa92855fcc6c9edbcefa2694396ba6b89add412703854735ba6e8d44a744fe13","a5781ded3a32013db58aa886fc6900e03aec0d59"],["P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond","lean",15574,"cfd4c9dd6d4749c3255b8dd450027fb7fbac743fa1af300fbf3a206e84160344","68a72bd499b88a894703938eda7384b8eac8e39f"],["P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond","olean",1305312,"ee0718369d518a5d0fd77b16a2d0b656782e8d855195cb8dcdba6513282e7d72","9f228a5db5c66d05b5fc7e106fc1d713f1b4e255"],["P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn","lean",11877,"a19e0fd38e0c1566efcf3ba7ed99e53dce6240c0229fb82693c602990a5dcf3d","9b37202fe4ecc8b7079cbd3245c5103b13803005"],["P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn","olean",817864,"355e2149b5f2fa5535f307a24a39d90e70aaaaeaafca7df9f9b6469c6aa6b546","6ec1b02bbe638c499862d64c7ae02dd9fbf5f114"],["P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming","lean",22905,"853a46714028ea1883b31a59b4e6fc8c1b7ddf7f4fb01d7e5f8dd1682dd93f84","2f118738e1a27ec3454ba6c5045d2fac310e36fd"],["P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming","olean",1722064,"9ae65dc7eb0d4c4f08e33fbeef3ae0c2a9424c7bfaea0f6cce056e3416c14c34","b5b2837071c2ebdc31acacd04809589111827f06"],["P196.Direct196Overflow.BThreeFourTenSaturated","lean",18195,"7fd9eac0776e19929505effe643d45cc0566ab5de023520deab551d05f63d918","1124ff20111d198baaf791fb5ef1a59f519b08b2"],["P196.Direct196Overflow.BThreeFourTenSaturated","olean",1332136,"3872447ff72778d6f09aff16ae23cc38ba7ee3d00adb1023e30b69244fb8afa1","468bba19972f17eb89d287b65e4f5fd6bfef3851"],["P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore","lean",21854,"7efe4d6a3c3b67cb0ad5c3d9399f3492cd2ec35b284657cd1ae9a87d4eff4288","25eb631f4cbfffa8a7d4340eba0bd1862b5f30d9"],["P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore","olean",2174808,"844cd6136b657483c6860c34db317d1baa11e569303846e105f4efc18cfdddc1","9bd2e728f34f5eb1bce9faa4fd424fa350e95822"],["P196.Direct196Nongrowth.KFourUnitFourEarlierImageCore","lean",12809,"b51d4357d6805a8f6e9a56b4443ce177764ac6e919e1049163cec75ea1430642","eac4e8087babb273ac80e610cdc63d26ff10a78f"],["P196.Direct196Nongrowth.KFourUnitFourEarlierImageCore","olean",1235272,"9acb31064473a7f82eaee4c89e58ed900048e5e55ba3f1d6e15bf3672e2eda14","ad3457b4dcac52f04fafedbfbb967c9b79a56c86"]]''')
FIXED_PREFIX_ADMISSIONS = {"P196.Direct196Overflow.BThreeFourTenSaturated":"c5dc3c42b75bc383d89840d82473288500161354","P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore":"ca2981a7a10e0dd1cfbafdedb92bc36a041222ae","P196.Direct196Nongrowth.KFourUnitFourEarlierImageCore":"dee0ff1fba8ea4ede211ef52ff5a1933130b16d8"}
FIXED_LIMITS = {"whole_seconds":284.58471205899997,"reserve_seconds":30,"proof_stage_wall_seconds":180,"proof_cpu_seconds":180,"tooling_wall_seconds":240,"rss_bytes":3221225472,"address_space_bytes":8589934592,"stack_bytes":67108864,"output_bytes":8388608,"threads":1}
PRIOR_ENCLOSING_SECONDS = 435.41528794100003
CUMULATIVE_ENCLOSING_CAP = 720
CHUNK = 1024 * 1024

class WholeDeadline(BaseException):
    pass

def require(value, message):
    if not value:
        raise RuntimeError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def check(raw, expected, label):
    got = identity(raw)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(got[key] == expected[key], "Identity mismatch: " + label + ":" + key)
    return got

def write_exact(path, raw, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()

def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".partial")
    with temp.open("wb") as stream:
        stream.write(json_bytes(value))
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temp, path)

def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "Missing regular file: " + str(path))
    before = path.stat()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(CHUNK), b""):
            digest.update(part)
    after = path.stat()
    require((before.st_size, before.st_mtime_ns, before.st_ino) ==
            (after.st_size, after.st_mtime_ns, after.st_ino), "Changed file during read")
    return {"bytes": after.st_size, "sha256": digest.hexdigest(),
            "permissions": after.st_mode & 0o777}

def proc_group_rss(pgid):
    total = 0
    for path in Path("/proc").glob("[0-9]*/stat"):
        try:
            raw = path.read_text()
            fields = raw[raw.rfind(")") + 2:].split()
            if int(fields[2]) == pgid:
                total += int(fields[21]) * os.sysconf("SC_PAGE_SIZE")
        except (OSError, ValueError, IndexError):
            pass
    return total

def proc_group_members(pgid):
    members = []
    for path in Path("/proc").glob("[0-9]*/stat"):
        try:
            text = path.read_text()
            fields = text[text.rfind(")") + 2:].split()
            if int(fields[2]) == pgid:
                members.append(int(path.parent.name))
        except (OSError, ValueError, IndexError):
            pass
    return members

def stop_group(pgid):
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(pgid, sig)
        except ProcessLookupError:
            return
        time.sleep(0.1)

def validate_fixed_batch(manifest, activation):
    require(manifest["task"] == {"taskId": TASK, "owner": "bowen", "agentNumber": 949},
            "Wrong fixed batch task")
    require(manifest["limits"] == FIXED_LIMITS, "Fixed batch resource limits changed")
    require(manifest["prior_controller_seconds"] == PRIOR_ENCLOSING_SECONDS and
            manifest["cumulative_controller_cap_seconds"] == CUMULATIVE_ENCLOSING_CAP,
            "Historical charge or cumulative allowance changed")
    require(manifest["provider_compile_replay"] == 0 and
            manifest["heartbeats_override"] is None, "Provider action or heartbeat override requested")
    fixed = []
    for spec in manifest["targets"]:
        fixed.append({"module": spec["module"], "source_git_blob": spec["source"]["git_blob"],
                      "audit_git_blob": spec["audit"]["git_blob"], "imports": spec["imports"],
                      "audit_module": spec["audit_module"], "audit_examples": spec["audit_examples"],
                      "audit_arguments": spec["audit_arguments"],
                      "source_queries": spec["source_queries"], "audit_queries": spec["audit_queries"]})
    require(fixed == FIXED_TARGETS, "Fixed one-target adapter source/audit contract changed")
    require(manifest["source"] == manifest["targets"][-1]["source"] and
            manifest["audit"] == manifest["targets"][-1]["audit"], "Terminal target pin changed")
    provider_bindings = [[r["module"], r["extension"], r["expected"]["bytes"],
                          r["expected"]["sha256"], r["expected"]["git_blob"]]
                         for r in manifest["provider_routes"]]
    require(provider_bindings == FIXED_PROVIDER_BINDINGS, "Accepted provider byte closure changed")
    require(manifest["core_admission"] == "c5dc3c42b75bc383d89840d82473288500161354",
            "Admitted strong supplier not selected")
    require(manifest["prefix_admissions"] == FIXED_PREFIX_ADMISSIONS and
            activation["prefix_admissions"] == FIXED_PREFIX_ADMISSIONS,
            "Exact original prefix admissions not bound")
    require(all(r.get("original_admission") == FIXED_PREFIX_ADMISSIONS[r["module"]]
                for r in manifest["provider_routes"] if r["module"] in FIXED_PREFIX_ADMISSIONS),
            "Restored prefix provider admission changed")
    require(activation["target_bindings"] == fixed and
            activation["provider_bindings"] == provider_bindings,
            "Current activation does not bind the exact batch and accepted providers")
    require(activation["prior_controller_seconds"] == PRIOR_ENCLOSING_SECONDS and
            activation["remaining_controller_seconds"] == FIXED_LIMITS["whole_seconds"] and
            activation["cumulative_controller_cap_seconds"] == CUMULATIVE_ENCLOSING_CAP,
            "Current authority omits retained accounting")
    require(activation["expected_proof_stages"] == 3, "Wrong fixed batch stage count")
    require(manifest["failure_policy"] == "STOP_BATCH_ON_FIRST_FAILED_OR_UNKNOWN",
            "Implicit retry or dependent reuse requested")


class Run:
    def __init__(self, root, manifest, activation, activation_identity):
        self.root, self.manifest, self.activation = root, manifest, activation
        self.work, self.evidence = root / "work", root / "evidence"
        self.work.mkdir(parents=True, exist_ok=False)
        self.evidence.mkdir(exist_ok=False)
        self.start_ns = time.monotonic_ns()
        self.deadline_fired = False
        self.cpu = min(os.sched_getaffinity(0))
        self.runtime_records, self.protected, self.products = [], [], []
        self.input_pins, self.compiled_target, self.compiled_pin = {}, None, None
        self.activation_identity = activation_identity
        self.budget_start_ns = self.start_ns
        self.bootstrap_restore = None
        self.current_process = None
        self.report = {"schema": "P196_ROOT949_ANCESTRY8_CONTINUATION_NATIVE_RESULT_V1",
          "status": "PREPARING", "module": MODULE, "task": activation["live_claim"],
          "github": {k: os.environ.get(k) for k in
            ("GITHUB_SHA", "GITHUB_REF_NAME", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_REPOSITORY")},
          "source": manifest["source"], "audit": manifest["audit"],
          "stages": [], "downloads": [], "proof_invocations_started": 0,
          "provider_compile_replay": 0, "allowed_axioms": sorted(ALLOWED_AXIOMS),
          "limits": manifest["limits"], "native_acceptance": False}
        self.save()

    def save(self):
        self.report["elapsed_seconds"] = (time.monotonic_ns() - self.start_ns) / 1e9
        self.report["budget_elapsed_seconds"] = (time.monotonic_ns() - self.budget_start_ns) / 1e9
        self.report["prior_enclosing_seconds"] = self.manifest["prior_controller_seconds"]
        self.report["cumulative_enclosing_observed_seconds"] = (
            self.manifest["prior_controller_seconds"] + self.report["budget_elapsed_seconds"])
        atomic_json(self.evidence / "RESULT.json", self.report)

    def remaining(self):
        return self.manifest["limits"]["whole_seconds"] - (time.monotonic_ns() - self.budget_start_ns) / 1e9

    def check_deadline(self):
        if self.deadline_fired or self.remaining() <= 0:
            self.deadline_fired = True
            raise WholeDeadline("Absolute whole controller deadline")

    def authority(self):
        self.check_deadline()
        claim = self.activation["live_claim"]
        require(claim["agentNumber"] == 949 and claim["owner"] == "bowen", "Wrong principal")
        require(claim["taskId"] == TASK and claim["status"] == "active", "Wrong live claim")
        require(claim["fence"] == self.activation["fence"] == 13, "Wrong fence")
        require(time.time() * 1000 < claim["expiresAt"], "Captured authority expired")
        require(self.activation["status"] == "AUTHORIZED_ONE_NATIVE_RUN", "Inactive authorization")
        require(self.activation["module"] == MODULE, "Wrong target module")
        require(os.environ["GITHUB_REPOSITORY"] == REPO, "Wrong repository")
        require(os.environ["GITHUB_REF_NAME"] == BRANCH, "Wrong branch")
        require(os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Rerun requires fresh authority")
        require(str(self.activation["run_id"]) == os.environ["GITHUB_RUN_ID"], "Wrong exact run")
        require(self.activation["run_attempt"] == 1, "Wrong bound attempt")
        require(self.activation["expected_head_sha"] == os.environ["GITHUB_SHA"], "Wrong bound head")
        require(self.remaining() > self.manifest["limits"]["reserve_seconds"], "No remaining budget")


    def download(self, url, path, expected):
        self.authority()
        require(url.startswith(("https://raw.githubusercontent.com/", "https://github.com/leanprover/",
                                "https://codeload.github.com/leanprover/")), "Unexpected download origin")
        path.parent.mkdir(parents=True, exist_ok=True)
        digest = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode() + b"\0")
        count, start = 0, time.monotonic_ns()
        request = urllib.request.Request(url, headers={"User-Agent": "P196-Root949-Native3410"})
        with urllib.request.urlopen(request, timeout=20) as response, path.open("xb") as stream:
            while True:
                self.authority()
                part = response.read(CHUNK)
                if not part:
                    break
                count += len(part)
                require(count <= expected["bytes"], "Download exceeds pinned size")
                stream.write(part)
                digest.update(part)
                git.update(part)
            stream.flush()
            os.fsync(stream.fileno())
        got = {"bytes": count, "sha256": digest.hexdigest(), "git_blob": git.hexdigest()}
        for key in ("bytes", "sha256", "git_blob"):
            if key in expected:
                require(got[key] == expected[key], "Download identity mismatch: " + str(path.name))
        self.report["downloads"].append({"url": url, **got,
            "seconds": (time.monotonic_ns() - start) / 1e9})
        self.save()
        return got

    def environment(self, toolchain, objects):
        env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
               if key in os.environ}
        env.update({"PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
                    "LEAN_PATH": str(objects) + ":" + str(toolchain / "lib/lean"),
                    "LEAN_SYSROOT": str(toolchain), "LD_LIBRARY_PATH": str(toolchain / "lib/lean"),
                    "LEAN_NUM_THREADS": "1", "NO_COLOR": "1", "TERM": "dumb",
                    "MAKEFLAGS": "-j1", "CMAKE_BUILD_PARALLEL_LEVEL": "1"})
        return env

    def stage(self, name, argv, cwd, env, proof=False, query=False, protected=(), expected_queries=None):
        self.authority()
        limits = self.manifest["limits"]
        if proof:
            require(all(fingerprint(Path(p)) == pin for p, pin in self.input_pins.items()),
                    "Source/provider changed before proof stage")
        before = {str(p): fingerprint(p) for p in protected}
        cap = limits["proof_stage_wall_seconds"] if proof else limits["tooling_wall_seconds"]
        cap = min(cap, self.remaining() - limits["reserve_seconds"])
        require(cap >= 2, "Insufficient stage budget")
        cpu_cap = limits["proof_cpu_seconds"] if proof else limits["tooling_wall_seconds"]
        row = {"name": name, "argv": argv, "cwd": str(cwd), "proof": proof,
               "started": False, "returncode": None, "status": "PREPARED",
               "wall_cap_seconds": cap, "cpu_cap_seconds": cpu_cap,
               "cpu": self.cpu, "child_umask": "0022", "peak_group_rss": 0, "limit_reason": None,
               "protected_before": before, "process_group_members_after": None}
        self.report["stages"].append(row)
        self.save()
        stdout_path, stderr_path = self.evidence / (name + ".stdout"), self.evidence / (name + ".stderr")
        def child_limits():
            os.umask(0o022)
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (limits["address_space_bytes"],) * 2)
            resource.setrlimit(resource.RLIMIT_STACK, (limits["stack_bytes"],) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (int(cpu_cap), int(cpu_cap) + 1))
            size = 64 * CHUNK if proof else 512 * CHUNK
            resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
        proc, start_ns, end_ns, stage_error = None, None, None, None
        usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            with stdout_path.open("xb") as out, stderr_path.open("xb") as err:
                self.authority()
                cap = min(cap, self.remaining() - limits["reserve_seconds"])
                require(cap >= 2, "Insufficient budget at process entry")
                row["wall_cap_seconds"] = cap
                start_ns = time.monotonic_ns()
                row["started_unix_ns"] = time.time_ns()
                row["started_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
                row["launch_state"] = "DURABLE_LAUNCH_INTENT"
                row["launch_intent_unix_ns"] = time.time_ns()
                self.save()
                self.authority()
                proc = subprocess.Popen(argv, cwd=str(cwd), env=env, stdin=subprocess.DEVNULL,
                    stdout=out, stderr=err, start_new_session=True, preexec_fn=child_limits)
                row["launch_state"] = "PID_OBSERVED"
                row["spawn_observed_unix_ns"] = time.time_ns()
                self.current_process = proc
                row.update({"started": True, "pid": proc.pid, "pgid": proc.pid, "status": "RUNNING"})
                if proof:
                    self.report["proof_invocations_started"] += 1
                self.save()
                while proc.poll() is None:
                    elapsed = (time.monotonic_ns() - start_ns) / 1e9
                    rss = proc_group_rss(proc.pid)
                    row["peak_group_rss"] = max(row["peak_group_rss"], rss)
                    reason = None
                    if elapsed >= cap:
                        reason = "STAGE_WALL_LIMIT"
                    elif rss > limits["rss_bytes"]:
                        reason = "GROUP_RSS_LIMIT"
                    elif stdout_path.stat().st_size + stderr_path.stat().st_size > limits["output_bytes"]:
                        reason = "OUTPUT_LIMIT"
                    elif time.time() * 1000 >= self.activation["live_claim"]["expiresAt"]:
                        reason = "CAPTURED_AUTHORITY_EXPIRED"
                    if reason:
                        row["limit_reason"] = reason
                        stop_group(proc.pid)
                        break
                    time.sleep(0.05)
                row["returncode"] = proc.wait(timeout=3)
        except BaseException as error:
            stage_error = error
            row["exception"] = type(error).__name__ + ":" + str(error)
        finally:
            end_ns = time.monotonic_ns()
            row["ended_unix_ns"] = time.time_ns()
            row["ended_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
            row["elapsed_seconds"] = 0 if start_ns is None else (end_ns - start_ns) / 1e9
            cleanup_ns = time.monotonic_ns()
            if proc is not None:
                row["group_members_before_cleanup"] = proc_group_members(proc.pid)
                if proc.poll() is None or row["group_members_before_cleanup"]:
                    stop_group(proc.pid)
                try:
                    row["returncode"] = proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    row["cleanup_failed"] = True
                row["process_group_members_after"] = proc_group_members(proc.pid)
                if row["process_group_members_after"]:
                    row["cleanup_failed"] = True
            elif row.get("launch_state") == "DURABLE_LAUNCH_INTENT":
                row["launch_state"] = "UNKNOWN_NO_RETURNED_PID"
                row["started"] = None
                row["process_group_members_after"] = None
                row["cleanup_failed"] = True
                self.report.setdefault("unknown_launches", []).append(name)
            else:
                row["launch_state"] = "NOT_ENTERED"
                row["process_group_members_after"] = []
            row["cleanup_seconds"] = (time.monotonic_ns() - cleanup_ns) / 1e9
            self.current_process = None
            usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
            row["cpu_seconds"] = ((usage_after.ru_utime + usage_after.ru_stime) -
                                  (usage_before.ru_utime + usage_before.ru_stime))
            row["reaped_children_peak_rss_bytes"] = usage_after.ru_maxrss * 1024
            row["raw_log_paths"] = [str(stdout_path), str(stderr_path)]
            if self.deadline_fired:
                row["status"] = "WHOLE_DEADLINE_REACHED"
                raise WholeDeadline("Deadline reached during stage: " + name)
            outputs = [p.read_bytes() if p.exists() else b"" for p in (stdout_path, stderr_path)]
            for key, raw in zip(("stdout", "stderr"), outputs):
                row[key + "_identity"] = identity(raw)
                row[key + "_inline_complete"] = len(raw) <= limits["output_bytes"]
                try:
                    row[key] = raw.decode("utf-8", errors="strict") if row[key + "_inline_complete"] else ""
                except UnicodeDecodeError:
                    row[key] = ""
                    row[key + "_utf8_error"] = True
            violations = []
            if sum(map(len, outputs)) > limits["output_bytes"]:
                violations.append("FINAL_OUTPUT_LIMIT")
            if row["elapsed_seconds"] > cap:
                violations.append("FINAL_WALL_LIMIT")
            if row["cpu_seconds"] > cpu_cap:
                violations.append("FINAL_CPU_LIMIT")
            if row["reaped_children_peak_rss_bytes"] > limits["rss_bytes"]:
                violations.append("FINAL_REAPED_RSS_LIMIT")
            if row["ended_unix_ns"] >= self.activation["live_claim"]["expiresAt"] * 1000000:
                violations.append("FINAL_AUTHORITY_EXPIRED")
            row["final_limit_violations"] = violations
            if violations and row["limit_reason"] is None:
                row["limit_reason"] = violations[0]
            try:
                row["protected_after"] = {str(p): fingerprint(p) for p in protected}
                row["protected_unchanged"] = row["protected_after"] == before
            except WholeDeadline:
                raise
            except Exception as error:
                row["protected_unchanged"] = False
                row["integrity_exception"] = str(error)
            row["status"] = "TERMINAL_PENDING_VALIDATION"
            self.save()
        try:
            if stage_error is not None:
                raise stage_error
            require(row["started"] and row["returncode"] == 0 and row["limit_reason"] is None,
                    "Stage failed: " + name)
            require(not row.get("cleanup_failed") and not row["process_group_members_after"],
                    "Stage process group not vacant")
            require(row["protected_unchanged"], "Stage input changed")
            require(not row.get("stdout_utf8_error") and not row.get("stderr_utf8_error"),
                    "Non-UTF8 stage output")
            if query:
                require(isinstance(expected_queries, list) and expected_queries,
                        "Missing exact per-stage query inventory")
                row["queries"] = parse_queries((row["stdout"] + row["stderr"]).encode(),
                                              [("axioms", symbol) for symbol in expected_queries])
            row["status"] = "PASS"
            self.save()
        except BaseException as error:
            row["status"] = "FAILED"
            row["validation_failure"] = type(error).__name__ + ":" + str(error)
            self.save()
            raise

    def public_blob(self, sha, path, expected):
        self.authority()
        require(re.fullmatch(r"[0-9a-f]{40}", sha) is not None, "Invalid blob identity")
        url = "https://api.github.com/repos/" + REPO + "/git/blobs/" + sha
        request = urllib.request.Request(url, headers={"User-Agent": "P196-Root949-Native3410"})
        with urllib.request.urlopen(request, timeout=20) as response:
            encoded = response.read(CHUNK + 1)
        require(len(encoded) <= CHUNK, "Blob JSON too large")
        value = unique_json(encoded)
        require(value["sha"] == sha and value["encoding"] == "base64", "Wrong blob response")
        raw = base64.b64decode("".join(value["content"].split()), validate=True)
        got = check(raw, expected, "Fixed input: " + path.name)
        write_exact(path, raw, 0o444)
        self.report["downloads"].append({"url": url, "decoded": got})
        self.save()


    def bind_bootstrap_restoration_budget(self):
        required = self.manifest["provider_routes"]
        require(len(required) == 264 and all(r["transport"]["kind"] ==
                "exact_data_restored_provider" for r in required), "Unexpected exact restoration scope")
        receipt_path = self.root.parent / (self.root.name + "-bootstrap") / "PALINDROME_RESTORE.json"
        require(receipt_path.is_file() and not receipt_path.is_symlink(),
                "Pinned artifact restoration receipt absent")
        raw = receipt_path.read_bytes()
        value = unique_json(raw)
        require(value["status"] == "RESTORED_EXACT_ORIGINAL_PROVIDERS",
                "Artifact restoration was not successful")
        require(value["manifest"] == self.activation["manifest"] and
                value["activation"] == self.activation_identity and
                value["restorer"] == self.manifest["palindrome_bootstrap"],
                "Restoration belongs to different fixed inputs, restorer or authorization")
        require(value["run_id"] == os.environ["GITHUB_RUN_ID"] and
                value["run_attempt"] == 1 and value["head"] == os.environ["GITHUB_SHA"],
                "Restoration belongs to a different run")
        started, ended = value["started_monotonic_ns"], value["ended_monotonic_ns"]
        require(type(started) is int and type(ended) is int and
                0 < started <= ended <= self.start_ns,
                "Invalid same-host restoration charge interval")
        require(value["elapsed_seconds"] == (ended - started) / 1e9,
                "Restoration interval differs from its receipt")
        require(value["provider_count"] == 132 and value["provider_file_count"] == 264 and
                value["restored_provider_bindings"] == FIXED_PROVIDER_BINDINGS,
                "Incomplete exact provider restoration")
        self.budget_start_ns = started
        self.bootstrap_restore = value
        self.report["bootstrap_restoration"] = {
            "receipt": identity(raw), "elapsed_seconds": value["elapsed_seconds"],
            "started_monotonic_ns": started, "ended_monotonic_ns": ended,
            "included_in_whole_budget": True, "additional_allowance": 0}
        write_exact(self.evidence / "PALINDROME_RESTORE.json", raw)
        self.check_deadline()
        require(self.remaining() > self.manifest["limits"]["reserve_seconds"],
                "Restoration exhausted the existing remaining allocation")
        signal.setitimer(signal.ITIMER_REAL, self.remaining())
        self.save()


    def raw_origin(self, origin, destination, expected):
        require(isinstance(origin, dict) and
                re.fullmatch(r"[0-9a-f]{40}", origin.get("commit", "")) is not None,
                "Missing immutable raw-file commit")
        relative = PurePosixPath(origin["path"])
        require(not relative.is_absolute() and ".." not in relative.parts and
                str(relative) == origin["path"], "Unsafe immutable raw-file path")
        url = "https://raw.githubusercontent.com/" + REPO + "/" + origin["commit"] + "/" + str(relative)
        self.download(url, destination, expected)
        return destination.read_bytes()

    def decode_provider(self, encoded, expected, wrapper, compressed_expected=None):
        packed = base64.b64decode(b"".join(encoded.split()), validate=True)
        if compressed_expected is not None:
            check(packed, compressed_expected, "Pinned compressed provider")
        decoder = zlib.decompressobj(wrapper)
        raw = decoder.decompress(packed, expected["bytes"] + 1)
        require(decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data,
                "Compressed provider is not one exact bounded stream")
        check(raw, expected, "Restored original provider")
        return raw

    def prepare_batch_inputs(self):
        m = self.manifest
        source_root, objects = self.work / "sources", self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        self.report["target_results"] = []
        for spec in m["targets"]:
            module = spec["module"]
            source = source_root / Path(*module.split(".")).with_suffix(".lean")
            audit = source_root / Path(*spec["audit_module"].split(".")).with_suffix(".lean")
            for kind, path in (("source", source), ("audit", audit)):
                if spec[kind + "_origin"] is None:
                    self.public_blob(spec[kind]["git_blob"], path, spec[kind])
                else:
                    self.raw_origin(spec[kind + "_origin"], path, spec[kind])
                path.chmod(0o444)
                write_exact(self.evidence / "inputs" /
                            Path(*module.split(".")) / (kind + ".lean"), path.read_bytes())
            require(re.findall(r"(?m)^import\s+(\S+)\s*$", source.read_text()) ==
                    spec["imports"], "Changed fixed target imports")
            require(re.findall(r"(?m)^import\s+(\S+)\s*$", audit.read_text()) == [module],
                    "Changed per-target audit import")
            require(len(re.findall(r"(?m)^example\b", audit.read_text())) ==
                    spec["audit_examples"], "Changed complete per-target audit")
            self.protected.extend((source, audit))
            self.report["target_results"].append({
                "module": module, "source": spec["source"], "audit": spec["audit"],
                "status": "NOT_ENTERED", "local_ack": None,
                "full_audit_examples": spec["audit_examples"],
                "full_audit_arguments": spec["audit_arguments"]})
        restored = []
        for index, route in enumerate(m["provider_routes"]):
            self.authority()
            module, extension = route["module"], route["extension"]
            destination = objects / Path(*module.split(".")).with_suffix("." + extension)
            transport, expected = route["transport"], route["expected"]
            kind = transport["kind"]
            cache = self.work / "provider_transports" / str(index)
            cache.mkdir(parents=True)
            if kind == "existing_Git_blob_UTF8":
                if transport.get("raw_origin") is None:
                    self.public_blob(expected["git_blob"], destination, expected)
                else:
                    self.raw_origin(transport["raw_origin"], destination, expected)
                raw = destination.read_bytes()
            elif kind == "existing_base64_gzip_parts":
                require([part["order"] for part in transport["parts"]] ==
                        list(range(1, 12)), "Foundation part order changed")
                parts = []
                for part in transport["parts"]:
                    pin = {"bytes": part["bytes"], "sha256": part["sha256"],
                           "git_blob": part["git_blob_sha1"]}
                    parts.append(self.raw_origin(
                        {"commit": part["commit"], "path": part["path"]},
                        cache / (str(part["order"]) + ".b64"), pin))
                packed_pin = dict(transport["compressed_object"])
                packed_pin["git_blob"] = packed_pin.pop("git_blob_sha1")
                raw = self.decode_provider(b"".join(parts), expected,
                                           16 + zlib.MAX_WBITS, packed_pin)
                write_exact(destination, raw, 0o444)
            elif kind == "exact_remote_encoded_record":
                encoded = self.raw_origin(transport["raw_origin"],
                                          cache / "original.zlib.b64",
                                          transport["encoded_identity"])
                raw = self.decode_provider(encoded, expected, zlib.MAX_WBITS)
                write_exact(destination, raw, 0o444)
            elif kind == "exact_base64_gzip_blob":
                encoded = self.raw_origin(transport["raw_origin"],
                                          cache / "original.gzip.b64", transport["carrier"])
                raw = self.decode_provider(encoded, expected, 16 + zlib.MAX_WBITS,
                                           transport["compressed_object"])
                write_exact(destination, raw, 0o444)
            elif kind == "exact_data_restored_provider":
                require(self.bootstrap_restore is not None,
                        "Exact provider restoration receipt missing")
                staged = self.root.parent / (self.root.name + "-bootstrap") / "RESTORED_PROVIDERS" / \
                         Path(*module.split(".")).with_suffix("." + extension)
                require(fingerprint(staged)["sha256"] == expected["sha256"],
                        "Bootstrap provider fingerprint changed")
                raw = staged.read_bytes()
                check(raw, expected, "Exact bootstrap-restored provider")
                require(self.bootstrap_restore["restored_provider_bindings"][index] ==
                        [module, extension, expected["bytes"], expected["sha256"], expected["git_blob"]],
                        "Wrong exact restored provider receipt")
                write_exact(destination, raw, 0o444)
            else:
                raise RuntimeError("Unknown selected provider transport")
            check(raw, expected, "Selected accepted provider")
            destination.chmod(0o444)
            if extension == "lean":
                actual_imports = re.findall(r"(?m)^import\s+(\S+)\s*$", raw.decode("utf-8"))
                require(actual_imports == m["provider_imports"][module],
                        "Accepted source import cone changed")
            self.protected.append(destination)
            restored.append({"module": module, "extension": extension,
                             "path": str(destination), "identity": identity(raw),
                             "mode": 0o444, "transport": transport,
                             "original_admission": route.get("original_admission"),
                             "original_authority": route.get("original_authority"),
                             "compile_replay": 0})
        require(len(restored) == 264 and len({r["module"] for r in restored}) == 132,
                "Accepted provider closure changed")
        self.report["providers"] = restored
        self.input_pins = {str(p): fingerprint(p) for p in self.protected}
        self.save()
        return source_root, objects

    def execute_batch_stages(self, lean, checker, source_root, objects, env):
        ready = {r["module"] for r in self.manifest["provider_routes"]}
        strict = [str(lean), "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
        for index, spec in enumerate(self.manifest["targets"]):
            self.authority()
            module = spec["module"]
            require(set(spec["imports"]) <= ready, "Dependent blocked: required module has no three-gate ACK")
            row = self.report["target_results"][index]
            row["status"] = "ENTERING"
            prefix = "module" + str(index + 1).zfill(2)
            rel = Path(*module.split("."))
            target, ilean = objects / rel.with_suffix(".olean"), objects / rel.with_suffix(".ilean")
            audit_rel = Path(*spec["audit_module"].split(".")).with_suffix(".lean")
            audit_object = objects / audit_rel.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            audit_object.parent.mkdir(parents=True, exist_ok=True)
            require(not any(p.exists() for p in (target, ilean, audit_object)),
                    "Target output already exists before its first compile")
            self.save()
            try:
                self.stage(prefix + "_proof01_compile",
                           [*strict, "-o", str(target), "-i", str(ilean), str(rel.with_suffix(".lean"))],
                           source_root, env, proof=True, query=True,
                           protected=self.protected, expected_queries=spec["source_queries"])
                pin = fingerprint(target)
                row["compiled_object"] = pin
                self.compiled_target, self.compiled_pin = target, pin
                self.products.extend((target, ilean))
                self.stage(prefix + "_proof02_default_replay", [str(checker), module],
                           source_root, env, proof=True, protected=[*self.protected, target])
                require(fingerprint(target) == pin, "Object changed after official replay")
                self.stage(prefix + "_proof03_full_audit",
                           [*strict, "-o", str(audit_object), str(audit_rel)],
                           source_root, env, proof=True, query=True,
                           protected=[*self.protected, target], expected_queries=spec["audit_queries"])
                require(fingerprint(target) == pin, "Object changed after imported audit")
                self.products.append(audit_object)
                stages = [s for s in self.report["stages"] if s["name"].startswith(prefix + "_")]
                require(len(stages) == 3 and all(s["status"] == "PASS" for s in stages),
                        "Module has no complete three-stage PASS")
                ack = {
                    "schema": "P196_ROOT949_LOCAL_BATCH_MODULE_ACK_V1",
                    "status": "THREE_GATES_PASS_NOT_ROOT_ADMISSION",
                    "module": module, "source": spec["source"], "audit": spec["audit"],
                    "task": self.activation["live_claim"], "github": self.report["github"],
                    "manifest": self.activation["manifest"], "runner": self.activation["runner"],
                    "prior_controller_seconds": self.manifest["prior_controller_seconds"],
                    "current_budget_elapsed_seconds": (time.monotonic_ns() - self.budget_start_ns) / 1e9,
                    "stage_records": stages,
                    "products": [{"relative_path": str(p.relative_to(objects)),
                                  **identity(p.read_bytes())} for p in (target, ilean, audit_object)],
                    "same_object_after_replay_and_audit": True, "provider_compile_replay": 0}
                ack_raw = json_bytes(ack)
                ack_path = self.evidence / "module_acks" / (prefix + ".json")
                write_exact(ack_path, ack_raw)
                require(ack_path.read_bytes() == ack_raw, "Module ACK literal readback failed")
                row["local_ack"] = {"relative_path": str(ack_path.relative_to(self.evidence)),
                                    **identity(ack_raw),
                                    "inline_custody": "ARTIFACT_ONLY_NOT_REMOTELY_RECOVERED"}
                self.report["inline_ack_cap_bytes"] = 1024 * 1024
                self.report.setdefault("inline_ack_encoded_bytes", 0)
                if len(ack_raw) <= 1024 * 1024:
                    ack_packed = gzip.compress(ack_raw, compresslevel=9, mtime=0)
                    ack_encoded = base64.b64encode(ack_packed).decode("ascii")
                    if self.report["inline_ack_encoded_bytes"] + len(ack_encoded) <= 1024 * 1024:
                        row["local_ack"].update({
                            "inline_custody": "COMPLETE_ENCODING",
                            "encoding": "base64-of-gzip", "encoded": ack_encoded,
                            "compressed_object": identity(ack_packed)})
                        self.report["inline_ack_encoded_bytes"] += len(ack_encoded)
                row["status"] = "THREE_GATES_PASS_PENDING_FINAL_INTEGRITY"
                for path in (target, ilean, audit_object, ack_path):
                    self.input_pins[str(path)] = fingerprint(path)
                    self.protected.append(path)
                self.save()
                module_result = {
                    "schema": "P196_ROOT949_FIXED_MODULE_RESULT_V1", "module": module,
                    "target": row, "stage_records": stages, "local_ack": ack,
                    "manifest": self.activation["manifest"], "runner": self.activation["runner"],
                    "external_admission": False}
                write_exact(self.evidence / "module_results" / (prefix + ".json"),
                            json_bytes(module_result))
                ready.add(module)
            except BaseException:
                row["status"] = "FAILED_OR_UNKNOWN"
                self.report["blocked_targets"] = [s["module"] for s in self.manifest["targets"][index + 1:]]
                self.save()
                raise
        self.report["status"] = "BATCH_THREE_GATES_PENDING_FINAL_INTEGRITY"

    def execute(self):
        self.bind_bootstrap_restoration_budget()
        self.authority()
        m = self.manifest
        source_root, objects = self.prepare_batch_inputs()
        standard_file = self.work / "STANDARD_LIBRARY_PINS.json"
        self.download(m["standard_url"], standard_file, m["standard"])
        write_exact(self.evidence / "STANDARD_LIBRARY_PINS.json", standard_file.read_bytes())
        toolchain, checker_root = self.work / "toolchain", self.work / "checker"
        toolchain.mkdir()
        checker_root.mkdir()
        archive = self.work / "lean-4.19.0-linux.tar.zst"
        self.download("https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
                      archive, {"bytes":343842845,"sha256":"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"})
        env = self.environment(toolchain, objects)
        self.stage("setup01_unpack", ["/usr/bin/tar", "--zstd", "-xf", str(archive),
                   "--strip-components=1", "-C", str(toolchain)], self.work, env)
        lean = toolchain / "bin/lean"
        require(fingerprint(lean)["sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
                "Lean executable pin mismatch")


        checker_archive = self.work / "checker.tar.gz"
        self.download("https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF,
                      checker_archive, {"bytes":13846,"sha256":"232175865b9e207480425051373d50d68328aa21eeaf2c1b438f2bd686a1aa85"})
        with tarfile.open(checker_archive, "r:gz") as archive_in:
            for member in archive_in:
                parts = PurePosixPath(member.name).parts
                require(parts and parts[0] == "lean4checker-" + CHECKER_REF and
                        not PurePosixPath(member.name).is_absolute() and ".." not in parts,
                        "Invalid checker archive path")
                require(not member.issym() and not member.islnk() and
                        (member.isdir() or member.isfile()), "Unexpected checker member")
                if len(parts) == 1:
                    continue
                path = checker_root.joinpath(*parts[1:])
                if member.isdir():
                    path.mkdir(parents=True, exist_ok=True)
                else:
                    stream = archive_in.extractfile(member)
                    require(stream is not None, "Missing checker archive data")
                    with stream:
                        write_exact(path, stream.read(), member.mode & 0o777)
        require((checker_root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
                "Checker source uses different Lean")
        self.stage("setup02_checker_build", [str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"],
                   checker_root, env, protected=self.protected)
        checker = checker_root / ".lake/build/bin/lean4checker"
        checker_identity = identity(checker.read_bytes())
        checker_mode = fingerprint(checker)["permissions"]
        self.report["checker_build_identity"] = {
            "source_commit": CHECKER_REF,
            "source_archive": identity(checker_archive.read_bytes()),
            "output": checker_identity, "permissions": checker_mode,
            "successful_build_stage": "setup02_checker_build",
            "historical_comparison_not_an_operative_pin": m["historical_checker_output"]}
        atomic_json(self.evidence / "CHECKER_BUILD_IDENTITY.json",
                    self.report["checker_build_identity"])
        self.save()
        policy = m["checker_build_policy"]
        require(policy["kind"] == "EXACT_OFFICIAL_SOURCE_BUILD_OBSERVED_OUTPUT",
                "Wrong checker build policy")
        require(policy["source_commit"] == CHECKER_REF and
                self.report["checker_build_identity"]["source_archive"]["sha256"] ==
                policy["source_archive_sha256"], "Checker source provenance mismatch")
        require(checker_identity["bytes"] > 0 and checker_mode == 0o755,
                "Checker object missing or wrong mode")
        checker_fixed = fingerprint(checker)
        require(checker_fixed["bytes"] == checker_identity["bytes"] and
                checker_fixed["sha256"] == checker_identity["sha256"] and
                checker_fixed["permissions"] == checker_mode,
                "Checker changed before fixed input binding")
        self.input_pins[str(checker)] = checker_fixed
        require(m["prior_controller_seconds"] + m["limits"]["whole_seconds"] <=
                m["cumulative_controller_cap_seconds"] + 1e-9,
                "Controller history would exceed cumulative budget")
        standards = unique_json(standard_file.read_bytes())["files"]
        require(len(standards) == 1471 and len({r["path"] for r in standards}) == 1471,
                "Wrong standard-library inventory")
        for row in standards:
            parts = PurePosixPath(row["path"])
            require(not parts.is_absolute() and ".." not in parts.parts, "Invalid standard path")
            path = toolchain / row["path"]
            got = fingerprint(path)
            require(got == {k: row[k] for k in ("bytes", "sha256", "permissions")}, "Changed standard library")
            self.runtime_records.append({"path": str(path), **got})
        for filename, size, sha in [
            ("libleanshared.so",153918616,"2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
            ("libleanshared_1.so",6120,"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
            ("libInit_shared.so",6120,"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098")]:
            path = toolchain / "lib/lean" / filename
            got = fingerprint(path)
            require(got["bytes"] == size and got["sha256"] == sha, "Shared-library pin mismatch")
            self.runtime_records.append({"path": str(path), **got})
        self.runtime_records.extend({"path": str(p), **fingerprint(p)} for p in (lean, checker))
        require(self.runtime_records[-1]["bytes"] == checker_identity["bytes"] and
                self.runtime_records[-1]["sha256"] == checker_identity["sha256"],
                "Checker changed between build record and protected proof gate")
        self.protected.extend(Path(r["path"]) for r in self.runtime_records[-5:])
        self.report["runtime_input_count"] = len(self.runtime_records)
        self.report["official_checker_source_commit"] = CHECKER_REF
        self.report["checker_object"] = fingerprint(checker)
        atomic_json(self.evidence / "RUNTIME_BINDINGS.json", self.runtime_records)
        self.execute_batch_stages(lean, checker, source_root, objects, env)


    def minimal_failure(self, reason):
        """No product capture or integrity rehash after the absolute deadline."""
        cleanup_started = time.monotonic_ns()
        proc = self.current_process
        cleanup = {"pid": None, "members_after": None}
        if proc is not None:
            cleanup["pid"] = proc.pid
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=1)
            except subprocess.TimeoutExpired:
                cleanup["wait_timeout"] = True
            cleanup["members_after"] = proc_group_members(proc.pid)
        cleanup["seconds"] = (time.monotonic_ns() - cleanup_started) / 1e9
        previous = self.evidence / "RESULT.json"
        if previous.exists():
            os.replace(previous, self.evidence / "RESULT_BEFORE_FAILURE.json")
        stage_keys = ("name", "status", "started", "launch_state", "pid", "pgid",
                      "started_unix_ns", "ended_unix_ns", "elapsed_seconds",
                      "returncode", "limit_reason", "raw_log_paths", "cleanup_seconds",
                      "process_group_members_after", "cpu_seconds", "exception")
        minimal = {"schema": self.report["schema"], "status": reason,
          "native_acceptance": False, "module": MODULE, "github": self.report["github"],
          "task": self.report["task"], "source": self.manifest["source"],
          "audit": self.manifest["audit"], "limits": self.manifest["limits"],
          "elapsed_seconds": (time.monotonic_ns() - self.start_ns) / 1e9,
          "proof_invocations_started": self.report["proof_invocations_started"],
          "unknown_launches": self.report.get("unknown_launches", []),
          "provider_compile_replay": 0, "failure": self.report.get("failure"),
          "target_results": self.report.get("target_results", []),
          "blocked_targets": self.report.get("blocked_targets", []),
          "bootstrap_restoration": self.report.get("bootstrap_restoration"),
          "stages": [{k: row.get(k) for k in stage_keys} for row in self.report["stages"]],
          "heavy_finalization_skipped": True, "failure_cleanup": cleanup,
          "raw_evidence_directory": str(self.evidence),
          "previous_state": "RESULT_BEFORE_FAILURE.json"}
        self.report = minimal
        self.save()
        print("ROOT949_NATIVE3410_RESULT_BEGIN", flush=True)
        print(json.dumps(minimal, sort_keys=True), flush=True)
        print("ROOT949_NATIVE3410_RESULT_END", flush=True)

    def finalize(self):
        self.check_deadline()
        proc = getattr(self, "current_process", None)
        if proc is not None and proc.poll() is None:
            stop_group(proc.pid)
            proc.wait(timeout=3)
        errors = []
        for path, expected in self.input_pins.items():
            self.check_deadline()
            try:
                if fingerprint(Path(path)) != expected:
                    errors.append("source_or_provider:" + path)
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append(str(error))
        if self.compiled_target is not None:
            try:
                if fingerprint(self.compiled_target) != self.compiled_pin:
                    errors.append("compiled_target_changed")
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append(str(error))
        for row in self.runtime_records:
            self.check_deadline()
            try:
                got = fingerprint(Path(row["path"]))
                if got != {k: row[k] for k in ("bytes", "sha256", "permissions")}:
                    errors.append("runtime:" + row["path"])
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append("runtime_read:" + str(error))
        for spec in self.manifest["targets"]:
            for kind in ("source", "audit"):
                path = self.evidence / "inputs" / Path(*spec["module"].split(".")) / (kind + ".lean")
                if path.exists():
                    try:
                        check(path.read_bytes(), spec[kind], spec["module"] + ":" + kind)
                    except WholeDeadline:
                        raise
                    except Exception as error:
                        errors.append(str(error))
                else:
                    errors.append("missing_exact_input_evidence:" + str(path))
        self.report["final_integrity_errors"] = errors
        self.report["runtime_inputs_unchanged"] = bool(self.runtime_records) and not errors
        self.report["source_audit_unchanged"] = not errors
        paths = []
        for spec in self.manifest["targets"]:
            relative = Path(*spec["module"].split("."))
            audit_relative = Path(*spec["audit_module"].split("."))
            paths.extend((self.work / "objects" / relative.with_suffix(".olean"),
                          self.work / "objects" / relative.with_suffix(".ilean"),
                          self.work / "objects" / audit_relative.with_suffix(".olean")))
        products = []
        inline_product_bytes = 0
        inline_product_cap = 4 * CHUNK
        for index, path in enumerate(paths):
            self.check_deadline()
            if path.exists():
                raw = path.read_bytes()
                product = {"relative_path": str(path.relative_to(self.work / "objects")),
                           **identity(raw), "permissions": path.stat().st_mode & 0o777}
                write_exact(self.evidence / "objects" / product["relative_path"], raw)
                if len(raw) <= 16 * CHUNK:
                    encoded = base64.b64encode(gzip.compress(raw, mtime=0)).decode("ascii")
                    carrier_name = "product_carriers/" + product["relative_path"] + ".gzip.b64"
                    carrier_raw = (encoded + "\n").encode()
                    write_exact(self.evidence / carrier_name, carrier_raw)
                    product.update({"encoding": "base64-gzip", "carrier": carrier_name,
                                    "carrier_identity": identity(carrier_raw),
                                    "compressed_identity": identity(base64.b64decode(encoded, validate=True)),
                                    "carrier_parts": 1, "artifact_carrier_complete": True,
                                    "remote_recovery": "NOT_OBSERVED_BY_RUNNER"})
                    if inline_product_bytes + len(encoded) <= inline_product_cap:
                        product["encoded"] = encoded
                        product["inline_status"] = "COMPLETE_ENCODING"
                        inline_product_bytes += len(encoded)
                    else:
                        product["inline_status"] = "CARRIER_ONLY_NOT_REMOTELY_RECOVERED"
                else:
                    product["encoding"] = "ARTIFACT_ONLY"
                    product["inline_status"] = "RAW_ARTIFACT_ONLY_NOT_REMOTELY_RECOVERED"
                    product["remote_recovery"] = "NOT_OBSERVED_BY_RUNNER"
                products.append(product)
        self.check_deadline()
        self.report["generated_products"] = products
        self.report["product_count"] = len(products)
        self.report["inline_product_bytes"] = inline_product_bytes
        self.report["inline_product_cap_bytes"] = inline_product_cap
        self.report["lossless_carrier_count"] = sum("carrier" in item for item in products)
        self.report["custody_qualification"] = "Full artifact remains authoritative; carrier-only entries are not remotely recovered by this runner."
        self.report["external_admission"] = False
        proof = [row for row in self.report["stages"] if row["proof"]]
        targets = self.report.get("target_results", [])
        passed = (self.report["status"] == "BATCH_THREE_GATES_PENDING_FINAL_INTEGRITY" and
                  len(proof) == 3 and all(row["status"] == "PASS" for row in proof) and
                  len(targets) == 1 and all(
                      row["status"] == "THREE_GATES_PASS_PENDING_FINAL_INTEGRITY" and row["local_ack"]
                      for row in targets) and
                  len(self.runtime_records) == 1476 and not errors and self.remaining() > 0)
        self.report["native_acceptance"] = passed
        self.report["status"] = "PASS_ONE_MODULE_THREE_GATES_FINAL_INTEGRITY" if passed else "FAILED_OR_INCOMPLETE"
        self.save()
        print("ROOT949_NATIVE3410_RESULT_BEGIN", flush=True)
        print(json.dumps(self.report, sort_keys=True), flush=True)
        print("ROOT949_NATIVE3410_RESULT_END", flush=True)

def parse_queries(raw, expected):
    text = raw.decode("utf-8", errors="strict")
    require("\x00" not in text, "NUL in Lean output")
    require(not re.search(r"(?m)^.*\b(?:error|warning):", text),
            "Unexpected Lean diagnostic in successful query stage")
    expected = [tuple(item) for item in expected]
    aliases = {}
    for _, full in expected:
        for alias in (full, full.rsplit(".", 1)[-1]):
            require(alias not in aliases or aliases[alias] == full, "Ambiguous expected query spelling")
            aliases[alias] = full
    def canonical(name):
        return aliases.get(name, name)
    events = []
    ax = re.compile(r"(?m)^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    for match in ax.finditer(text):
        values = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")
        events.append({"kind": "axioms", "name": canonical(match.group(1)),
                       "axioms": values, "start": match.start(), "end": match.end()})
    check_names = []
    for kind, full in expected:
        if kind == "check":
            check_names.extend((full, full.rsplit(".", 1)[-1]))
    if check_names:
        check = re.compile(r"(?m)^(" + "|".join(re.escape(x) for x in sorted(set(check_names), key=len, reverse=True)) + r")(?=\s|:|\()")
        for match in check.finditer(text):
            events.append({"kind": "check", "name": canonical(match.group(1)),
                           "start": match.start(), "end": match.end()})
    events.sort(key=lambda row: row["start"])
    observed = [(row["kind"], row["name"]) for row in events]
    require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))
    for index, row in enumerate(events):
        if row["kind"] == "check":
            end = events[index + 1]["start"] if index + 1 < len(events) else len(text)
            body = text[row["start"]:end].strip()
            require(":" in body and len(body) > len(row["name"].rsplit(".", 1)[-1]),
                    "Incomplete #check output")
            row["complete_type_output"] = body
    return {"status": "PASS_ALL_ORDERED_QUERIES", "events": events,
            "expected_output_count": len(expected),
            "raw_log_bytes": len(raw), "raw_log_sha256": sha_bytes(raw)}


def main():
    require(len(sys.argv) == 4, "Expected manifest, activation and fresh output root")
    manifest_path, activation_path, root = map(Path, sys.argv[1:])
    manifest_raw, activation_raw = manifest_path.read_bytes(), activation_path.read_bytes()
    manifest, activation = unique_json(manifest_raw), unique_json(activation_raw)
    check(Path(__file__).read_bytes(), activation["runner"], "Runner activation binding")
    check(manifest_raw, activation["manifest"], "Manifest activation binding")
    require(manifest["status"] == "PREPARED_REQUIRES_SEPARATE_ACTIVATION", "Wrong manifest status")
    require(activation["source"] == manifest["source"] and activation["audit"] == manifest["audit"],
            "Activation source/audit mismatch")
    validate_fixed_batch(manifest, activation)
    run = Run(root.resolve(), manifest, activation, identity(activation_raw))
    def deadline(_signum, _frame):
        run.deadline_fired = True
        raise WholeDeadline("Absolute whole controller deadline")
    signal.signal(signal.SIGALRM, deadline)
    try:
        run.check_deadline()
        signal.setitimer(signal.ITIMER_REAL, run.remaining())
        write_exact(run.evidence / "MANIFEST.json", manifest_raw)
        write_exact(run.evidence / "ACTIVATION.json", activation_raw)
        write_exact(run.evidence / "RUNNER.py", Path(__file__).read_bytes())
        try:
            run.execute()
        except WholeDeadline:
            raise
        except BaseException as error:
            run.report["failure_type"] = type(error).__name__
            run.report["failure"] = str(error)
            run.report["traceback"] = traceback.format_exc()
            run.report["status"] = "FAILED_DURING_EXECUTION"
            run.save()
        run.check_deadline()
        run.finalize()
    except WholeDeadline as error:
        run.report["failure"] = str(error)
        run.minimal_failure("ABSOLUTE_WHOLE_DEADLINE_REACHED")
    except BaseException as error:
        run.report["failure"] = type(error).__name__ + ":" + str(error)
        run.minimal_failure("FINALIZATION_FAILED")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    return 0 if run.report["native_acceptance"] else 1

if __name__ == "__main__":
    sys.exit(main())
