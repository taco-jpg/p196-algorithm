#!/usr/bin/env python3
"""Disabled age-to-repaired-PI pair; original strict/replay/full-audit engine."""
import base64, gzip, hashlib, io, json, os, re, resource, signal
import subprocess, sys, tarfile, time, traceback, urllib.request, zlib
from pathlib import Path, PurePosixPath
MODULE = "P196.Direct196Nongrowth.KFourUnitFourPositiveInterior"
REPO = "taco-jpg/p196-algorithm"
TASK = "NONOPERATIVE_SUPPORTED_ADOPTION_REQUIRED"
EXPECTED_AGENT, EXPECTED_OWNER = None, None
BRANCH = "ci/root949-three-four-ten-native"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
FIXED_TARGETS = json.loads(r'''[
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourActualAgeCore",
    "source_git_blob": "396bfd2e381ab9073a7d9ed2490051a0dd15048a",
    "audit_git_blob": "bc3866b574f6185f29afb44c00095445434e0bcc",
    "imports": [
      "P196.Foundations.LychrelDigitSums",
      "P196.Direct196Overflow.Finite110"
    ],
    "audit_module": "ImportedAudits.Root949ActualAgeCore",
    "audit_examples": 2,
    "audit_arguments": 10,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width",
      "Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width47"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width",
      "Direct196Nongrowth.KFourUnitFourActualAgeCore.actual_nine_before_palindrome_width47"
    ]
  },
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourPositiveInterior",
    "source_git_blob": "991f64eecf04ce5ab09b430eb6cf3c4ae0f2e459",
    "audit_git_blob": "25107339dbac72a40b9ce3553a5ab6301e1cf582",
    "imports": [
      "P196.Direct196Nongrowth.FourEntryStrong",
      "P196.Direct196Nongrowth.KFourUnitFourRetainedIncomingPorts",
      "P196.Direct196Nongrowth.KFourUnitFourPositiveInteriorCore",
      "P196.Direct196Nongrowth.KFourPositiveExitResetCore"
    ],
    "audit_module": "ImportedAudits.Root949PositiveInterior",
    "audit_examples": 4,
    "audit_arguments": 48,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourPositiveInterior.same_supplied_positive_interior"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourPositiveInterior.same_supplied_positive_interior",
      "Direct196Nongrowth.KFourUnitFourPositiveInterior.RetainedIncomingPorts",
      "Direct196Nongrowth.KFourUnitFourPositiveInterior.InitialIncomingPorts",
      "Direct196Nongrowth.KFourUnitFourPositiveInterior.IncomingInteriorRestriction"
    ]
  }
]''')
FIXED_PROVIDER_BINDINGS = json.loads(r'''[["P196.Foundations.LychrelDigitSums","olean",13922984,"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","63f80c5d3211e3835241337b7622593246519fb3"],["P196.Foundations.LychrelDigitSums","lean",218799,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","8a865176625283648a8a20dd2411ed77670eb0a2"],["P196.Agent104P620Witness.PrefixInverse","olean",621872,"d779a5706f135900b3e3020bfa39db83b1a95714706f1433af64befa24ed95cc","041e8cd73f6159c35361b55dcd1cb7591a36702f"],["P196.Agent104P620Witness.PrefixInverse","lean",10333,"0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e","c9ba79545ec486297946c418014190f1e6f3a1f0"],["P196.Agent104P620Witness.ActualPrefix","olean",976840,"9c5fe30a4f93795dd654a0b8366a608b588fb007d7d984142d85902dd855de16","7cd926df87bdca9f2e8066fec3d81d6abe41bb80"],["P196.Agent104P620Witness.ActualPrefix","lean",12661,"12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5","bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647"],["P196.Agent104P620Witness.PrefixCertificate","olean",353120,"3e3da072918e47138b09d3844b06d6d8945620805b5516a47c3ccdc1bcc11278","4ca0c39cefaea177d70e9ac91f151f106c61b44d"],["P196.Agent104P620Witness.PrefixCertificate","lean",7753,"2b125b95c61604da41821eee4e58ce9a50f4039a7e43117a42194e6560adfca9","ad2f0d745b82ac796e7008894254f753ee396817"],["P196.Agent104P620Witness.LongRowsBase","olean",37288,"2f7b1c2642209bb72f042266b06973bc554a5aff23b7bd10add34380a83ddca5","2c3b7c3c86f189813473bd103b4f891e6926cbd5"],["P196.Agent104P620Witness.LongRowsBase","lean",1088,"42eaa76087cdb47ffbfaeb49ee13e09120fc1ed0ea16034703cef6e85f9fb59a","431a6c7377bffbf8e1e0f8fed58c025b791c7f7e"],["P196.Agent104P620Witness.FastInverse","olean",551568,"f522f5c7b5b2cab22727ebf65aa41b40f38b4fef402fa9122e4471ebf5cde6f8","1bf4076b4a42ceceea7038b082173613cf6bbba7"],["P196.Agent104P620Witness.FastInverse","lean",7070,"5687c6ff30c63fe23eaf807aa1b53b52fbb2ab318bc53e583894bfa730685e38","a5e80f654296ce09aae0d129ece2f3448e74c8b4"],["P196.Agent104P620Witness.FastRowsBase","olean",42512,"0445899cef56f19924247ff14cbcfde8b738c928118ac2753860ed9a884f2fe3","e39631b29243c0436891f9e3731cf3008e471a8c"],["P196.Agent104P620Witness.FastRowsBase","lean",853,"d8d6594dc14fbd827e2a8e1937b0729b64e0aa33f54378428b7d527df812446f","9758211e88204abc6b892f460bf6c0dac386c406"],["P196.Agent104P620Witness.PalindromeBridge","olean",194472,"9dd932cb8bd3371a40736759050e85dcc96438fbc44c34623de628d476980890","9020e039adf586a44ef3e9332b7177c2957fda67"],["P196.Agent104P620Witness.PalindromeBridge","lean",7688,"67810ebba4444aaa82bfe4824fe761ab39bcbecc2586c7f31cfe045c99810ea8","0d9ed78cb9e12252b4e6564e61e362d4a36b5f81"],["P196.Agent104P620Witness.ShortBoundary","olean",1088544,"a3a69b971ddfe891cf7629ae9ea7780b5bcfe3ce617bcb68559a32ab80244dd6","cf2ad717112a85443d9f651d180f1751bb74aedf"],["P196.Agent104P620Witness.ShortBoundary","lean",11729,"99a6ef062750ce50ee1ffa11bcf178e5dca628b2a219d944fe6c1995c251132b","122f92db189b242d8cb2d2ebeff7f0db28f77f34"],["P196.Agent104P620Witness.Agent124PrefixK","olean",972352,"4e0e3c8241a7204f46211cb5180c6c6570b924716c73810964198f578dfb4d19","2fa751064d35e06e30317a6ee8f85314454b8ca4"],["P196.Agent104P620Witness.Agent124PrefixK","lean",19080,"af9f666849f967a71b7f8fe7b7bff6f6bdf16395faeb4c2380270c52dde214f8","9d68408664dbc5d4f2ef39015b5cb0cbb7a37397"],["P196.Agent117P2641.Agent124PrefixR","olean",201352,"6fe5615e4fd1b9fb7a385654770c5394dd0bb5fbf0f88f06af1776a6d9f90b7b","e62d8cc537ba796beb3d794b0d859fbe2a7456c6"],["P196.Agent117P2641.Agent124PrefixR","lean",5673,"1b5b038f33f0c0221d7c70215aa5981d6d02d7b5f4ab80315a94c6975a3400f7","187ee398deddde7422de05ac3a197655e6cb774f"],["P196.Agent117P2641.Agent124LeadOne","olean",321872,"2b7d980295b37489d8325f3a8d39039335d164ea1022892f8d0ccf059d738dd5","c3e46bccbcedc29180c494c13965600eccd66d3c"],["P196.Agent117P2641.Agent124LeadOne","lean",7463,"b97445e66ecd32ce441cfc65eb07a9c798ee069a3fadd1b64be93dabaee80a58","a4124680dba7cca16a68fee3c91d84381c9a7237"],["P196.Agent117P2641.Agent124PrefixL","olean",658384,"ecf18abb69279ba955decba9ba45582b71a709a23eeb91fe8f2a061b67b5ac7c","ff5101bfaf89714ca7feed05018ea33ea076fccb"],["P196.Agent117P2641.Agent124PrefixL","lean",10080,"cbe4a61984667ae8ffca3d2c6fcdcdd4aa7b2559d93139727a53d26252f18e33","17fc2a9f8d1c60db1e86e4edeca3e4ef02470b50"],["P196.Agent117P2641.Agent124FastPred","olean",435480,"272cd17aa36f824543bc30c0f50e7ab45c18255fe2a378a5ebc37f538a2f31dc","df970c41e3fc303435155f041960fe7e17f1a703"],["P196.Agent117P2641.Agent124FastPred","lean",8157,"d55da586d84aaa176794e56b1ef66cfb798da83ec950071685f6b39d42f7c425","33e346f1b60ada17e1a47e9aa2138b3cdbdcb1b8"],["P196.Agent117P2641.Agent124CodeCert","olean",860072,"c8d2a48fd98fbad991315a54cc918e8bb24281412c29dd45f5c5740c5509a395","3c14a16ab4b80a7a03022270aae3eee83f5aaced"],["P196.Agent117P2641.Agent124CodeCert","lean",16407,"9509a0dae4d4726411d4e6599a420f14553ab47b73a1d36190931dd617f39495","f1234771c7942a5af9dc0f08731f2f2c1e9818c0"],["P196.Agent124ForwardInvariant.Agent124Forward","olean",348656,"12a647c550d88b4ccaf09a6a6bd6cfcfbfedf19fdbdc8d5faef55f2d89a1a0ca","0fe8270501e0d0e44091f2548617af09a1ba9421"],["P196.Agent124ForwardInvariant.Agent124Forward","lean",8542,"b999af4fce6bebefbc517522d2d6489c43b74626fef3ba6bdb388e6e39a83453","81b4aa1677282a13aea40acec8a3209b0664ba31"],["P196.Direct196Overflow.Finite110","olean",80232,"68e1e48efd2970f4cc938f73b952ced8ba88785ab0e0eeb136e95cd21c2e75a1","6c7f59805c4a287ae1868916fb1aad5785783553"],["P196.Direct196Overflow.Finite110","lean",1683,"1ff4bcbec4805fd32f581a33c314c9716b6e9dded32d871882d015472542ab33","130ed9941a670774117bc1fc2a2c1109170d3af8"],["P196.Direct196Overflow.ZeroGapA","olean",289528,"d276f585a7e5f5b2578ed4c0bccf46aba0acd061cd0b5d6b0e44440a72ab5e5d","f0f1a76b3848917cc206f1e7c778d9ae3c6fc652"],["P196.Direct196Overflow.ZeroGapA","lean",4677,"0123f64845508b2afa25a575c875139641129b4671a783cfb6fee14ebac8bae7","214ad919e544f1f0c7b1ceaf873cc497da4e50b9"],["P196.Direct196Overflow.ZeroGapB","olean",202680,"30d530fba92056a84014b19e3f0a8eecf05e87e3ab475ffb229072a9beeacbca","7951ad9098a4d20397667b5298c38f8d31fc66ce"],["P196.Direct196Overflow.ZeroGapB","lean",4250,"54c7c63bfb761b9e026a0d89ce9741270724ead47aad0f6770d6c0e1786bc030","e814090f9c39f35c99f4eef0abdaa6bdd4c298f3"],["P196.Direct196Overflow.ZeroGapBActual","olean",121880,"3c796a8fa312eacd64583acd24ab37508eb98e2e65581aeaa5093b98e455f31c","4500e55c53cfa170db3a58d7ab65a29eefed97f3"],["P196.Direct196Overflow.ZeroGapBActual","lean",2419,"103666f822c48a9488106f82b1f4a7a429ab02917e8e6fe1224e125d0d0fb832","a7c8d8e6d3e1d7e53f594e863488e070820c9af6"],["P196.Direct196Overflow.ZeroGapAActual","olean",70360,"0d8afda527ef3a23c42ee1be38d23d286d64a0ba3e8a17d24a2782b227ab0cb3","fab31c65d8f4d8ea14fa5d022f0cb7b16c46b2da"],["P196.Direct196Overflow.ZeroGapAActual","lean",1511,"24ad8f3df25db7b72ca2d66a40eeaba13188db1f9b48c4f318cef7ca599dd0ff","2d330a5f8887f3d3f84233a6f942c7d4e0ab6a1b"],["P196.Direct196Overflow.ZeroGapBWhole","olean",335408,"b58095c4a95a9287987843098093d8dce62b69e0c365e30b6b26ea5d6ae5b6cd","c7df3ced9d558fdd6cd0527596b84cc5a2bd9a8f"],["P196.Direct196Overflow.ZeroGapBWhole","lean",5028,"8e15e501de3ac66c11a247b0d0016c60e6e32e813d22b9edc2cb6dc3cab9ff19","f7048144dff964a3e9a70cb44b13dd24a2e8be42"],["P196.Direct196Overflow.ZeroGapAWhole","olean",318584,"c4b706f52b5e2a741117a32aea68d43fe73f7e35e31fba76eafeb0e4b666139d","db97531b6ed96d36c714c8c74e2453422784dd9c"],["P196.Direct196Overflow.ZeroGapAWhole","lean",4217,"f2bb631185010bb504ed231c2ec81caf67f77eedee0212c6ecc4662aa07e64d3","3006b70420fca0f6586c3bdf5c115c78d91f2914"],["P196.Direct196Overflow.ZeroGapAImageWidth","olean",254744,"0ce9fb9b586971217d23d65b008e65042e68882eb2ff2106a353e37196e44771","01e3da4a66421f573508d2a8d82173cb18493b96"],["P196.Direct196Overflow.ZeroGapAImageWidth","lean",3365,"1458c5b58c9944f572bca39860a3a4efbdc3c13d2995c2fb1cb11b68fc9d9932","4f3317f307c3b922ab4778abea36368dc8cbc1e6"],["P196.Agent124ForwardInvariant.A124W3Data000","olean",2173120,"febfc46adde892a1576cb43af4c004958fae00c8a630e8509833be59add95063","2b93298285ce818bbfabf19c444b41c46aa40299"],["P196.Agent124ForwardInvariant.A124W3Data000","lean",47093,"a187a2ca29a66df8b9c0946d13723c4afa374835651cd46b790932296718a7d6","e67df34f67fd8800f7549e0733b242be34324fb2"],["P196.Agent124ForwardInvariant.A124W3Data001","olean",2172064,"72522f9a246da35088a2141ce3793ac01ebad90f0d56a99ea2bde8394c7d97b5","4ba24867f2dc326203e31d6e6ce5655c268760d7"],["P196.Agent124ForwardInvariant.A124W3Data001","lean",48686,"4cfd2e35e2983b66b6671ca070975994ed5022237fbcd29dd9316b75ec73aeae","e8fc3151f65252daa0b29411f66444c55aeef128"],["P196.Agent124ForwardInvariant.A124W3Tree","olean",41144,"4118c012b2cccc8a4d65e69a1d80999f8ad62c7553538f79c9e8b57deedf6f74","79ade79403db5e83bb3f5ac8e249d645ab974242"],["P196.Agent124ForwardInvariant.A124W3Tree","lean",774,"c6c129d427e2b87fa3a17ed5951d3918ec5c33def5e8bac2599a3f8f7c81d0a6","46db660016cf59b08212b170d08a1fcf6f1dd273"],["P196.Agent124ForwardInvariant.A124W3Fwd000","olean",26960,"a23de947b60f5e18230ed9013b1aa7d546a40bb82509dc24fd32a2ce53d88188","ac91aadba3824277ddd7af349b2808800da5f8e9"],["P196.Agent124ForwardInvariant.A124W3Fwd000","lean",743,"4545dbb660cefe0ce667ae1eae0fd38c7885009f552298cfe8abcf8049a8cc1e","b0352393da7bf068b1c34e1b3d24d9bdc00325ed"],["P196.Agent124ForwardInvariant.A124W3Fwd001","olean",26960,"ce2e0d336e5e6da46b38a87a716f168bb1d417ef43974e498301f287ae885d22","532db70b5b1834c929eb844247c84802c92a22ed"],["P196.Agent124ForwardInvariant.A124W3Fwd001","lean",743,"945c2c2c9f4457ef9509cefad0280725c3aca9957e44b738240b40e6495df651","8dfcf714a7cc5c5e8528238360ab1e5a4f15e044"],["P196.Agent124ForwardInvariant.A124W3Fwd002","olean",26960,"0923f24ae7163211930fdac65ba5e3b49c04aaa68f76572d7c312cbd0bce9268","ed308be9d313f2a8f223f82160215ffdea907f10"],["P196.Agent124ForwardInvariant.A124W3Fwd002","lean",743,"6ffa4a6aeef7c4b7af19be18b9917b9bb8a3f6e824df03410b2c9189d105432c","6594ac38d1364dc501ede6d145ce84939dc059f3"],["P196.Agent124ForwardInvariant.A124W3Fwd003","olean",26960,"1578f59bee05a454d2d9e26efeff76e9ee4a7d16f4003ec5721c62d61fd047e7","3f53ae0f39a2bfac2d2fb7b51db950802ed14be8"],["P196.Agent124ForwardInvariant.A124W3Fwd003","lean",743,"fa42c6dc597490673a17af1dc9ae15298d1142f17e941e38b5545b69f960c101","8c2f10fa78445b118ca89ea0c9484f356c2f7c89"],["P196.Agent124ForwardInvariant.A124W3Branch","olean",38072,"06f9dc53459f00628959e97653762ec8a93e20902d6fd0ee08382dc8ed524394","9ab3519f75acfe46732ffaba36a166252b203065"],["P196.Agent124ForwardInvariant.A124W3Branch","lean",1422,"c2fd0d5303e7a8a1e189df7aa20a1c07124984a01e435ad517170a3320d7a921","67c568fe4700c5ba9fbd028071e4b85a37145055"],["P196.Agent124ForwardInvariant.A124W3Final","olean",46480,"a5fae2649b3a64d32726e21c08eec19abc7f933618373a4043f9648ca5cd70de","27bed097414469f260174088a949a9523cb368bc"],["P196.Agent124ForwardInvariant.A124W3Final","lean",1816,"f2b990f651f121dc8c0036b586175e16ecee9c35590efc5e8fa57be1b1d6dd7c","1a0a060799de7456027e361da08047cc64fc0e4a"],["P196.Direct196Overflow.ForwardPrefix","olean",176856,"e590dbdcccdb717c69f66beb65e9f0606a2a2f2f1f2c5de108ff309bcdde463a","cdc00d56db5d60e7d3eb33c30c0f003adbe0c4a7"],["P196.Direct196Overflow.ForwardPrefix","lean",5027,"8bcda9bd08518591b79c05323dac515eed865c9fded8334851c2eedf855d8271","184ab69243849aff1ccc1cf83d5f2e69abb19f5d"],["P196.Direct196Overflow.Prefix11011","olean",181992,"399e6d65385a8823cb8c366773a8e793d54213feacead8b44dca9700b56fbbcd","5d4f15cea8aa032cdbb00a20335766627f4a8036"],["P196.Direct196Overflow.Prefix11011","lean",5258,"c286c63976e7f7109cc5e87fc1bdbfd634c9c94185dbd86b036533f5e2b6defe","085a86eff75bbd18807770be658814d3b741b576"],["P196.Direct196Overflow.Prefix1011Fifth","olean",687768,"a5b88e4d1f34e8e452ce60ddbdbbb9b74ecd302c0c1abb4d777b899e19cdb265","360b3884fe03f4660b4825b11ca5a1d0b24e34c3"],["P196.Direct196Overflow.Prefix1011Fifth","lean",13464,"8ecb026fb62d7e18a27b13ddd53b264d38d7a8a36154a8c0268fe8444d3454c3","fe56b9aae5973708ab4af09008ea250e7e4fca87"],["P196.Direct196Overflow.Boundary","olean",147976,"7058f5c95198fe23d124991ce60fcb1efc079349158abdf2febbff47a3f5fa33","a21916948e0a6cdcb6bec4c0882e7df525ac62d1"],["P196.Direct196Overflow.Boundary","lean",4534,"eb8577105f4cc91bc890a1d917269413e0447b43473efdb18d8321c9d5cf8a42","adb61fec6fec5a9fcfb94dd483ba9e0bd8b100b5"],["P196.Direct196Overflow.Prefix10101SixthData","olean",1552528,"c3cca5775db795277dc0544dbb2a5ee0e13711bc24ed7a8b712ae643a185631c","33a871efa4bc1ddce14660290278e56098f209e0"],["P196.Direct196Overflow.Prefix10101SixthData","lean",39784,"f146aad8514564829b18bb6951c5f8111c4bc16bea11b832e5c4acc6e006635f","2103dccd8b22ce7adb7c0e82ef16f4b4e1782d83"],["P196.Direct196Overflow.Prefix10101SixthRows0","olean",42360,"af8124d147683cdbbc97beb3566db97ae71d1fc5dd4103f9f1bcc157aebe5d3a","5708d71f8c8e559c13e3c783e05cd350447dc360"],["P196.Direct196Overflow.Prefix10101SixthRows0","lean",1875,"1489f2b5dd04cd5d2c641c4403da4aeff0c9980e7ec9c2354a96f671def10258","4617461d210541bda3094e7dc586d5decc2b1453"],["P196.Direct196Overflow.Prefix10101SixthRows1","olean",42224,"3fb85527fd4f003865be4ad40afde1e2375ca274adaed0ca4f95e3ccd5259477","f78f9ecc9adeb5c6a8fba8160dc9c42823720d75"],["P196.Direct196Overflow.Prefix10101SixthRows1","lean",1874,"12569c34f5233830d7c48153547ca271f0adfd60178b058f9187f6cf47c0eb7d","442d5d7b2930f9c7804d2822800bd53366f46db2"],["P196.Direct196Overflow.Prefix10101SixthRows2","olean",42360,"cbd6386b30c3e0b80b914813feb5314cc32b3ddbdc808a3959dbcac930caa23e","5dbbc2706512f0a35c0406f432a0d695ba749b30"],["P196.Direct196Overflow.Prefix10101SixthRows2","lean",1874,"396fdfd46f09b451333af82d6df3619555d1229555367fffe986bb03eb94c92a","3dc372dc09acd64384350977a64f7a0799687a9c"],["P196.Direct196Overflow.Prefix10101SixthRows3","olean",40936,"79ad460db50182acee30b47f380bdcabb96fabe1825e7372570d6adefaae8cbe","095855a18c33971bb259b3247c93bb4e5f41aee3"],["P196.Direct196Overflow.Prefix10101SixthRows3","lean",1793,"4a82aa50c6fff9f523ff86d5b4c255917c5453d8dd98529904e4cf47cf9fa6fc","ddd7893f879d3d56fea525ec7cbc931c72c3928c"],["P196.Direct196Overflow.Prefix10101SixthShort","olean",119720,"c0305807e20ad46ebb77379208bb3408bad67fe4613f7c71ffdb70c0434ad1ea","cfd34e1df65349534ca8ea7d744169826d618664"],["P196.Direct196Overflow.Prefix10101SixthShort","lean",1232,"80b592df68e1e6baf5aa995fd0e0d74a238da354f9ba3463b5d4432be610e513","0b084cae48937cab6b94138e7a53aaa48b44c8c9"],["P196.Direct196Overflow.Prefix10101Sixth","olean",132976,"c3e54ad939958a5070d50eb00a8a3f6d4a755d3fd1ef668dc34301e453a90908","68c55c9be1ffc985e9f898c3a7c795f265ae1717"],["P196.Direct196Overflow.Prefix10101Sixth","lean",5122,"f8d8fbf626297b06c2d28308fe4c3a32338bc136e2a0792b37b2642ef5c9bd2e","28f39d78d849b526ea8fb17e7528b9cb2382a446"],["P196.Direct196Overflow.Prefix1100Sixth","olean",585464,"d1cca0ed11ac171fc85f568cd39467cde14b1b8ca3699d1d0dbdd53e2c855a65","4193055ab9d2ab98adda9e8e1bd9cff3a4235911"],["P196.Direct196Overflow.Prefix1100Sixth","lean",11152,"65c9592668fbc3db53be4b0cad95a700ac692d0f183cca4cbc655b70c9d0cf76","2a085a7e3511a3a5facc7bf6b83eb9a393201875"],["P196.Direct196Overflow.DigitBoundary","olean",127560,"d6581143e2bbc07aa0932c0eb3eeb59fd7e236d7a7c1de96fa82afc4ec5bec72","0e96b3369f013d724386717b88d024d26cb001a2"],["P196.Direct196Overflow.DigitBoundary","lean",3378,"bcb7c426d74c53221daad1ba979418e3401c8b1a13aef63da9eb8e24c631cbdc","79304b62939c62bab5aca62bac2b9c192f97aee6"],["P196.Direct196Overflow.SixthBoundary","olean",151688,"02bc254caf7f30e4a21e09df5807c820fe161688118fc1db8dfc3cad7b70a7c1","30122300876f76b8603628b938ab5294e1744b16"],["P196.Direct196Overflow.SixthBoundary","lean",6150,"51a3a15c358d22c2a6951af7fc0d7d5540c838f53803a16f091e3780668a9f83","90ee5ee4743eaaaec8e2627df1a1d48e0d5a79a4"],["P196.Direct196Overflow.Prefix101001SeventhData","olean",5903240,"0cd3499ddc40466f591e542fcbbe5037a5e9916700c7925c9c44415a4cafc43b","58bcd01aea9cf299168489856fee686add455ac4"],["P196.Direct196Overflow.Prefix101001SeventhData","lean",163441,"0129a4e7d2e91b3b48960e821328484b04e40910f49450ab7c764873ec31337e","d8c0c4c0531ff03ef67228712110a075794d4de0"],["P196.Direct196Overflow.Prefix101001SeventhRows0","olean",42368,"25921bcb9dfc0a6ba044191093b256ca2bd01d0cd7ab5d39deff0ccd546bca65","65f2b004141bb2cc0be8db883c0191c6da8d144a"],["P196.Direct196Overflow.Prefix101001SeventhRows0","lean",1898,"a0671895388759ca3e1dcbd382fe50db0304967c70558d8bb2c3ff98d1613d27","54f9178add19c4d6a912ca3739c15c6b4ba7c205"],["P196.Direct196Overflow.Prefix101001SeventhRows1","olean",42232,"1f07091ad022f1921379805267c08f0233862ed24b516b8047c5b98199c49063","a19c0023e488e5eb193fb3329b766e7e5ae0ca02"],["P196.Direct196Overflow.Prefix101001SeventhRows1","lean",1897,"95535e3117e1aec68c38e4d30c8b4db847b8f3112e01ecac29aaf424f822be0a","5e0beadac0e986a293f98d26194093a6787cd423"],["P196.Direct196Overflow.Prefix101001SeventhRows2","olean",42096,"6cfede0565f4862c0905f568699e82104ca507ee2244c141bc42648173ef278e","4b8ab76bcc59fcb8f172cd304e61fec5289ca10f"],["P196.Direct196Overflow.Prefix101001SeventhRows2","lean",1897,"971b96dad2bb7774d888f546169fec817c6dade380e43207840b8692a4054140","d30128edc58eab72312ae0125ee74b2add4b5792"],["P196.Direct196Overflow.Prefix101001SeventhRows3","olean",42232,"30041253b5c4595f3f0782775f3824517a914437dfe6a08b42361973c1cfdc87","fc7ef683ce06caf4778626199b55095fd32b5e82"],["P196.Direct196Overflow.Prefix101001SeventhRows3","lean",1897,"a2b2292bee8625d2b3b4ad903e748c297caa6eb3d08516456ddf99964330d350","a89eaf32005c16ef30a5196c857456586fd8671a"],["P196.Direct196Overflow.Prefix101001SeventhRows4","olean",42368,"150dd40cf31401b8ec3fc9922097ace3501422d0ed8c625b7ee0e2a9b9de029b","7369b7206262817b67a4bfe0ee16f9d0077ed3e5"],["P196.Direct196Overflow.Prefix101001SeventhRows4","lean",1897,"124a244ff698f4224829826fbe43fc079a4bea2dcf9ad5ddb1649f90f46d0deb","441a6fd6f1d1250f4d7219bf944ca132ae8da73d"],["P196.Direct196Overflow.Prefix101001SeventhRows5","olean",42368,"b921b9b8d17d68eddc0addcf6c4d4ca41d187961559a6ef999b093f458892ad7","553690852c5292830784a1d1611d39394509b193"],["P196.Direct196Overflow.Prefix101001SeventhRows5","lean",1897,"2f46921642037614be07732b3a7451fc6aaeced509f8c6984102a2de89fbc7a6","aaa3ddc1a213620155a297549013450f201bab51"],["P196.Direct196Overflow.Prefix101001SeventhRows6","olean",42504,"98128482dcf38058c7616a05b03ba28410372c8c8cdc7ba90a72ccddeeb310e6","064ee08daac907fb3aa01ce21f416f0fbf9347c7"],["P196.Direct196Overflow.Prefix101001SeventhRows6","lean",1899,"a97052e2b927714d7a7895be98714255ed5273d98c953ef1a7a927921556253c","8f1268138e2386547d9516b6b16b4ded6f1af7a9"],["P196.Direct196Overflow.Prefix101001SeventhRows7","olean",42504,"f21722f2f119e545adf144500f9ccb3ac5b4a2dff613e1bc58ab663d2aaefc12","ca182651a9b00e26f47a1b5a4f0a6a1327dbecf0"],["P196.Direct196Overflow.Prefix101001SeventhRows7","lean",1898,"4ed9be44d9d284838ca39e5df9176f8691dfea092aa178b0d8104414adfb6307","35e7ea70c8e25a814fcb0454cd20a1c051dc9755"],["P196.Direct196Overflow.Prefix101001SeventhRows8","olean",42504,"fdef1e141e4fcff9510510b9a746f6f6f0365473753b11ada8ff32c3ea1d5c78","c00a0fee644fb89503b0bcc79ca3cf92f637134c"],["P196.Direct196Overflow.Prefix101001SeventhRows8","lean",1899,"9caa591eee11cdd962e0f77e964fbea8bd0219cdd0dd2c692c93ec04b1e2f6fa","df10b2aa1cb600d2aaf8091dd9cd04504124007b"],["P196.Direct196Overflow.Prefix101001SeventhRows9","olean",42368,"e326a5f0d993035c2d0a5b77c2e918b611a63341ff9732fae11fc5917d87113a","bd0eac002f622234271514d04d58b133549afbf2"],["P196.Direct196Overflow.Prefix101001SeventhRows9","lean",1898,"aed3850dce41c79bab21f7ca679fb99c7389ed6476986ba3272fbf3076d9156e","4f16e3460b68a51af270c24393840d2d68c01a5d"],["P196.Direct196Overflow.Prefix101001SeventhRows10","olean",42640,"b3104fc7ecfb53b1eb0374b0dd9c9602c060c48c8f6d722488b41a828e6360a8","0ce68c5f8e22fb58c072b009609e35d0dfd81fd3"],["P196.Direct196Overflow.Prefix101001SeventhRows10","lean",1897,"3a85bb98e4853fedd07d486a5e25c4aa54314cddb297557fd77c615acb31ff5e","c044206599adbc82bd5c090bbc78c873e851a3bf"],["P196.Direct196Overflow.Prefix101001SeventhRows11","olean",42232,"a07ca802870baeb086147378e3b10ba1678f0d912f68b1864906f8253431c8ca","897c99bd665260ac2326f3ee86881990f36e854e"],["P196.Direct196Overflow.Prefix101001SeventhRows11","lean",1897,"f3b1d9d7f961e80aa44104dac702c33474a84f29657aa0148f6f4fb465d51a25","861e9a9d3c38ae0197330e7d1c0e20b599f70588"],["P196.Direct196Overflow.Prefix101001SeventhRows12","olean",42232,"b9dbd9e3b61b331f179a459b78d8f9919b9b6fba58b509bd5da6bf5615394630","e3dcc667e7e87a9edd6e8faf8d716bbb5d22eae7"],["P196.Direct196Overflow.Prefix101001SeventhRows12","lean",1897,"68350686d264f6eb813c2e92db7a4f1515783e75b79cf81e8c840c3b63118edf","57e6940b275fe45b7854f3a7550e50fa9962d7e9"],["P196.Direct196Overflow.Prefix101001SeventhRows13","olean",42232,"eb270a2414dda5dee21221300cbb41fefa842308aead77e7645f683566bbde90","32435c7e8baca5a45b4122e73eefd8d04b3570b7"],["P196.Direct196Overflow.Prefix101001SeventhRows13","lean",1897,"981490d8aefa1309dd2efb1d62bca70fb04145c298c2c710f482f21a73433b47","24740479aa1ed1c431d73cd6e68c5f9b1da14545"],["P196.Direct196Overflow.Prefix101001SeventhRows14","olean",42232,"f90e636522e8342071a826a56d12b838f7b2f8bf9157512a501ebcd297d729c5","0c06758b917385be18b20e6f0752f3572a08cc00"],["P196.Direct196Overflow.Prefix101001SeventhRows14","lean",1897,"e04ce321d31cb5c18938160bd4f5765cbe66061913fe614d58c6647871aef959","f677af1c543e8093a8ae54e24f34cd9cea2374ba"],["P196.Direct196Overflow.Prefix101001SeventhRows15","olean",40944,"49d58b9b6ca67bc8a297c18a7991c46121e4b151fedf66dd905da56a58280cd6","3568db51785aa377b21ae5773e9fe18dfd00c057"],["P196.Direct196Overflow.Prefix101001SeventhRows15","lean",1815,"4d47bea394ee0779a4c08f8ca348eac00c7c854e4ba83381db73e1af4af3489a","fd7ab0f27a72e99a130c2c75d426df87c316f50a"],["P196.Direct196Overflow.Prefix101001SeventhShortBase","olean",62912,"509866372ac480dff342a6821a407d9dde5a4623e4c500594fc945e390c0918b","2c0569f8ff795f5a2eec1af32adc1f369a3e78a7"],["P196.Direct196Overflow.Prefix101001SeventhShortBase","lean",1201,"892913c2723bed9800538ad4bbc456b0ccffb54040635a4a13f2872c0e5ad701","9138e08599866d645b920bcc5d8691b69919e1ff"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices0","olean",25448,"3866f2d60c8649d291a353f3168697fd56f7cd048e90c3d7a3f5399dd268872d","c938ed02b8bcac64074c0004388ddd3e42fe52cc"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices0","lean",692,"c98993394eddd3ba130c394e7ea8fbb18498656f48a89de9c791fc6ec267a356","81426a42290bd0b61bf629087f2e2942df26e212"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices1","olean",25448,"18a28b674abb9e4910e5cab535d67d72a6e156387cf2d5c3db9d0ce6914d976c","bc55e7683a641f705bafffb1db89d5f0f6d38c88"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices1","lean",692,"27ba73250b7f77ef3c7c7239c2f4ad98d246ea6c1da0a4ddebbade36d7a68105","0f0ba6324a8032f54b94c06f60f1630c854504ed"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices2","olean",25312,"8f58deefcfaf316571517c01e44aecdfb0023ad74cce17f730dad66b42f74711","da0ed3d2bd7beb989c6b3e72e56f5cbe64836f41"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices2","lean",692,"9e22d75862bd7656e3f76b9ecb05ad8d5855dfe3abf4a3c4ba317987f97f49af","da65982f94dc3be58ef06b623e4a8dfa2b109f8d"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices3","olean",25312,"6e6a54ab4d32e701628e02d3771e2027e9b35bdfa61d3c4bb58e33bb7d60a54a","cdd4159e0f9ec0085d3130d8860709fd8c4b3c54"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices3","lean",692,"d6038862f2eefd477de990e9cfc0483d8d4b69a25f319205e97c8e4fb9f637f3","9cbd89568d2bb54a23d7c75aaab3865436ec162b"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices4","olean",25448,"15bcafa0aba68ce11f48c36464e7d5c9f8b83b1b72aa465e2060a30bf4416fec","06b8cddb01e35213c0feedc90e27f4516690138e"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices4","lean",692,"cf9d5880aaebf1ce5627796bec72ba28e2e21eb8d45caea88193a58a8d2eef2e","4a7b213a42c3ac96f838be4dc5af8ed97dee41cb"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices5","olean",25448,"76e5a093be55c08688dd09f98ad4b7232cd71b37bc1f10ecac172aabea27cfca","c07ce4ecb7e158c200e4ceff0399c1ba3284a14b"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices5","lean",696,"e4f2a8aaacbf426f9ded48327922178d2f9fd057198c17e186d2d2e44b824e08","4520ab69903d8b6fc06359f393213ce991f1da86"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices6","olean",25448,"6d69e11c7cd80cba1c9d156562ed8cf9fe4f42eecbf25d5e4c3e8994a9ea4271","93aa4fbc1ce7bb5fc318000bb8d93228f0d91273"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices6","lean",696,"46aebe71b1a629e250565d18b29ce66e19a19f4910028201a47df21e4d866318","349ff1a890b885a473247edd34960a90ab44c9f5"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices7","olean",25448,"5cb30f1066ebfcb73beddb4a7e40dd7b5291d8247f66f68dc2c2dc4c30fbbc3a","e645585b5441692c0439cfcb2dad02b3da500e27"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices7","lean",696,"e2683282eb9307510e8afe696e446dc9a59fd8054717872411f870cd571bcca4","589913ffb5898462bc38739478040a1c2102c1c1"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices8","olean",25448,"7245abf739ecc9d7cfaa45dd4269726d0e6eac3acdb15113c8714481c50b4f5f","461e82a5544ec3792447d02178a3173876bd3ed7"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices8","lean",696,"3015c0dfa38d79040e11834341155d4d2dd94ece5a9397b349f37ce7009ab3df","1def75d3b87ef587ab4d4b499df158f41565761d"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices9","olean",22960,"bd93fb1d64be755da77e61e7303fcec1310fbab4d39b09d67014e39beda1ccb0","c75d76380fd02af4c4a85917e9d3b0105ffa7011"],["P196.Direct196Overflow.Prefix101001SeventhShortSlices9","lean",512,"6e284b79534ceca32f89c5152ffa9fd174b9f60e4d1f78f03727a01d38b90f45","2f6454f3160dca2f1a639b752e13d71a2c878856"],["P196.Direct196Overflow.Prefix101001SeventhShort","olean",590040,"3b313ca466c825da64e30641f59b1fa6a971745157ceb1f33fc5b47222df94de","8780b120cb959766128f99b2483e28fc8e2c654c"],["P196.Direct196Overflow.Prefix101001SeventhShort","lean",3618,"c45d72f7cc6944320cdf120503832e0fd0e95e203adfd15788b3985c0446e6bc","675af33f6dff2022fb150e06c6fe7ace47c42b56"],["P196.Direct196Overflow.Prefix101001Seventh","olean",234880,"df96bccaf3c75ed138121c4e8b954165958a866a737e368df7fb1eaba7c68827","8da059af01f6e80adaf5035225f0c10dac5d2422"],["P196.Direct196Overflow.Prefix101001Seventh","lean",9863,"24d23afa9b711ec019bf1d94347c7f4058f2b53c05b875466c140d255d986773","f153da84613ced7e3770a90af4d54efcca61802e"],["P196.Direct196Overflow.SeventhBoundary","olean",175544,"c2ddf29d6c2a9fd08524950a71e5d36c4957cf3f502ca6745e9dc32810895ec8","178ab4004c487d8204fddfae3413816d3d26f41b"],["P196.Direct196Overflow.SeventhBoundary","lean",5647,"eb486257c20d39ac70b4642f61ec94f57a93c4b8a403137257bc9482fa8a8967","845942ebadc3e09a5fad2156a8b59e3ef6332e40"],["P196.Direct196Overflow.ZeroGapCoverage","olean",695512,"98c6e60618e247fa221520ef54f9ec3d789737c87926ad94f297960e596415f7","3693e7e7e094c4accf7a95d58f84ca7f875f98f3"],["P196.Direct196Overflow.ZeroGapCoverage","lean",7746,"560f46f31647c6df431dd102770a66483c14a2a2c87738542318311447586fe0","c46b7fcf083f4211a94258cd1437dc638d50d4e0"],["P196.Direct196Overflow.ZeroGap196","olean",217648,"343656bc7d8edbf62c4203ff5dd72bde6754c3f72d6a7abb94d23d825f79b8a5","c4ea9947bd0f9d34c7ad04dd657a172b74f6ee21"],["P196.Direct196Overflow.ZeroGap196","lean",4148,"69df3f087b1c8a5483666b84e4fca31d2e1a48568d567e4eee6f082e5152bfe7","489bd194b7c1a1a2c2714ff1032248ce1986a3fd"],["P196.Direct196Overflow.ZeroGapBImageWidth","olean",240080,"ec7b4ff67151b33e790b0966736e3fdcfad40295ae5432ed63bd85730da75d69","0f9082f2b4ab6181f41862023925cd28b2d6f2ba"],["P196.Direct196Overflow.ZeroGapBImageWidth","lean",3825,"e0504be525eb7a28ec455714ff46ef95e624d98d4e20594f832c415a64b5d7e7","f07ed0697c495098bf93e8e92252591f32b4f2da"],["P196.Direct196Overflow.ZeroGap196Strong","olean",248160,"63f363eed2f1117df458bcf58f4f193711085bfcfd0a1b51c20e5f5ce4b0f8a9","d50db03b712613915902fb9261958dbc76e1c935"],["P196.Direct196Overflow.ZeroGap196Strong","lean",4915,"3a730006baf93f7f1340348baec1af14f88834357a719cb19699633b296e177c","5503f29dbed759705e966c45db32c060f1ab0415"],["P196.Direct196Overflow.ZeroGapBSecond","olean",432936,"1afa87aa8b3ac645a36356fc341fee5d1479f366e504c839c319d2e9cfe84d36","93bff851bb1157bc89a44006b6abdd7925a22061"],["P196.Direct196Overflow.ZeroGapBSecond","lean",6302,"99da38bcc990bf2cfae749d3eb90d2f0bc9708ce5b3ae99dfb5bbfaa5ef92abf","fddec40fd8e327f6e93f631ee272fd0c79e8bbe4"],["P196.Direct196Overflow.ZeroGapBSecondActual","olean",432568,"362feb78dd3d4d1cbfddd98ccc063f9ad10a0acb7848ea6a0a760bd9a47c3300","e57d8c8f66f70e8094ff0de391e389fc7cb3d8cd"],["P196.Direct196Overflow.ZeroGapBSecondActual","lean",6613,"a94f2745ce0b60ee3f9e0e8a9f45bf1628eba0b1de36a65404c148ada282d521","404821121adf6c2a8c7adb277dfeffb17b11e7bd"],["P196.Direct196Overflow.ZeroGapASecond","olean",478912,"eee8b5af9b787395ccbd4fb2b4e956baa21a0539b0ea00639c4b026b9aa965d3","2ad24c89b3b1e9fddcb79d5934bc5e817997f5f2"],["P196.Direct196Overflow.ZeroGapASecond","lean",4466,"2440ce8fc2b39d26be4d821b38b34f86f94ca1e10c2c512e68bfb567843bc6cd","a3d206e444ce5e8ae16aa7a206d46fb4bbf0e755"],["P196.Direct196Overflow.ZeroGapASecondActual","olean",488640,"9b190849a7eecda3514114915270bb1458f9e4d25e2f63eca1173aa66d6e23e0","fd70b7a7aa06cee657160275f03a67315b70c8e0"],["P196.Direct196Overflow.ZeroGapASecondActual","lean",6941,"277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8","0627fd8413ed702cf77112898a4be969d1be6e7b"],["P196.Direct196Overflow.AOddSourceHistory","olean",2284072,"34b717c267d5876bf061bd30b87d8e020d08cc853649ffbcc0c5c3144a52651e","eb37666857865f45bd4c67023946ef60d402e970"],["P196.Direct196Overflow.AOddSourceHistory","lean",14005,"daff1b9fad3d1f73755334c0a53975f3e5329be86f73776b61933e6fd2648372","714f38726185a7a1bb1e5fdeb153de0dcd4a4fca"],["P196.Agent107FoldedTransducer.Agent107TransducerDefs","olean",360240,"b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878","9fbc6057e834119daa7e89f4c6dfc5c60e35da1b"],["P196.Agent107FoldedTransducer.Agent107TransducerDefs","lean",3209,"2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014","7742b0b922e0e2de96fa9fba46253f11d211bac2"],["P196.Direct196Overflow.AFourthColumnObstruction","olean",207160,"9023721cd704fbb990b88587f8e7b034c9ac0f3f4f6f2ad5575d5979bcdb8339","e05a5108e2186eebf0951915af2c4112d25cbe32"],["P196.Direct196Overflow.AFourthColumnObstruction","lean",2739,"e1154830f52fa110bce4e6e56b73da1717ae61fba0cd74ac1b923841069a4a25","20a2923dae60a857dd9f0520bd28ba562a04b9ad"],["P196.Direct196Overflow.ANongrowthEntry","olean",506600,"ece7fc28d54618f0ee447481d89f39fbab81d1e36c040bcb3f9acba1ea59c87b","c42972008f5dc2dd47822bfb5f1bf2fbf52dd2b5"],["P196.Direct196Overflow.ANongrowthEntry","lean",8076,"9e2842149adbbb88be47c7e77f3a699def8820d7f5f5c80001d617399a7cbaae","4b675613b537d07847973f894002941b1a673922"],["P196.Foundations.PeriodObstructions","olean",1277280,"fed4e5086e2081f8dc5b9061bd7d22584f7517a38942f691a28ebeac798a4eca","5f515babbdf30f66526426a019cd21faad8173e0"],["P196.Foundations.PeriodObstructions","lean",11080,"83102a949036799a929ba72d74ce9d76bc2a11cb3adf61e0bc06b6013b22991a","a89dda20e9a9b3452f7d0272b4fbd28f7d6ce119"],["P196.Agent2OverflowFibers.Agent2OverflowActual","olean",264048,"39e6acde86c8ed853d59e7ce6af303754dfb6699d24d6432524e51d2593d91d7","0d330e4eeeaee95bcc169b3066452025b278849e"],["P196.Agent2OverflowFibers.Agent2OverflowActual","lean",5794,"5b76ac1c652b943eabddbfe4fce22fc2f41df7ec699c6f657c86cece67628825","0390aaa446809f079e405eaa53745f707da4f130"],["P196.Direct196Overflow.AOddSourcePrefix","olean",876040,"cafaff356ad72cab0bc64d536b7239ae193b073c9bc78df4d967a9703c28f369","fb3be06c5a839e448265070796cdab183290f170"],["P196.Direct196Overflow.AOddSourcePrefix","lean",7848,"86a4244c5854c6773637d2677a6cc18c24e7eb625f3a009fde525e625f815102","28f4b65d8e66cb3fda31d16dcc0d3739afd0f49d"],["P196.Direct196Overflow.RegularInverse","olean",248640,"f1c0174071ad4582bb692739e15f4f8c2c3751a649786ba8ecc083701b58e8b1","20ff899a23fba3bd8a00da904b681c325fa4d039"],["P196.Direct196Overflow.RegularInverse","lean",6930,"33f00338236472b9856bf8bb5969b9c25015a096f72299356a175a722a0fa8fa","b222da8869fd89265b732ef8b031c432944b2ad7"],["P196.Direct196Overflow.ReflectedRun","olean",100272,"a4480d76f728269b60823f9fd97dc9f031ecf9b7d42713e77b569d7ba7c22388","26c60a1737cf29d691c27bdfea4d3f171eab9105"],["P196.Direct196Overflow.ReflectedRun","lean",3097,"36e0f5b9e3d2b4d9eef6c21aa88d44d5bd88cdf1f1943b98a09f1e3e54ae0e38","c1aec2a5171d55dca26a2dbaaf75d7ac20a64f7f"],["P196.Direct196Overflow.ZeroGapBValue","olean",214024,"82e05a049b5687453b829ed87b2abafe3087065f3b77634027c9e16f488a9802","4f06797f18b2ce1a96c2eb8c472a6d3c0124282e"],["P196.Direct196Overflow.ZeroGapBValue","lean",5631,"c200004ec668dd868dde0b36563e7a7890876a39317262ccbcb45c7ad1910a06","75510d455b4b59890aff3ae74438df8ec1b2c607"],["P196.Direct196Overflow.ZeroGapAValue","olean",265400,"e21b9fcb3313547f5449fd107fb9ac181adcdb7e885c276c1e7d8494cf170530","49ed2f5f7b21c31295eee40fe179b60a872929ee"],["P196.Direct196Overflow.ZeroGapAValue","lean",5883,"1e4c092d40433d9c7a9ad70875c1d8b9c025e41e5bc1cb57ba61dd4d82f54801","c80b24579a176ad0cea5a39417ffff8db61d9fc8"],["P196.Direct196Overflow.ZeroGapAFull","olean",724760,"ccd693077dab88fb9f027c2055eacbffdd49db84574da59239e40d508ff6f3f8","bd08070c7313bc7c0d657eafd31ac410da643154"],["P196.Direct196Overflow.ZeroGapAFull","lean",9570,"c96f79bcd59e6a73013b85091deed5f43078957c586af8ddf069d6ced555fd4b","6425829d0dd63b757486f766ffc0ac6c9feb6d63"],["P196.PaperEvenProfiles.Main","olean",567208,"da2f625344d83e95cfdb6f30715b1ce46096daf24ad067d9de00aab717f4bc7f","9c12bd74a9bff78389fc957d99c20c7afde5fcda"],["P196.PaperEvenProfiles.Main","lean",9911,"c9af964470f0f5400acf45e738dae991ee5c1281419f71ab1821e462706611d9","67167b098ce2276da50218bd37ad802365724c13"],["P196.Direct196Overflow.ZeroGapAFirstHit","olean",263984,"4d0ffe1472b439306d3a3e675abb4925ea6cd3a85eed71f7fcc1655cd91fe887","f704bb972a5f27ec4634c34e88fb54b0c8861165"],["P196.Direct196Overflow.ZeroGapAFirstHit","lean",5241,"078d54468523c2db1ae240f5b55a78f5a09787cbfb077207c5ba9089447a1664","825fad1a624305569a7b32d265788a798c8656e0"],["P196.Direct196Overflow.ZeroGapBFull","olean",416040,"f4931ce818ff0f8d17bde4e894dc08cdbc0acb2783d18eae9b7cda37ebb2ad39","85eeb97cd9c1cbfeac598c7c334637f627b97019"],["P196.Direct196Overflow.ZeroGapBFull","lean",5923,"3f71da3139958506932cb84b10cafaae20c0f429179e240d17519947a43daf16","10a937002a6182ca329a7acf0cd691071a7fe697"],["P196.Direct196Overflow.ZeroGapANine","olean",748088,"ad90c7cbbcdf70eb5769bd60fed35a9979883ad72c013c5fe55ae8f90bfc993e","574a1aca63a5ff0c78a3d5dd4c36a7935684e4fb"],["P196.Direct196Overflow.ZeroGapANine","lean",9428,"fa166e791c92b8699a4ed67a10ef93247dd069c9032a00c988d4df3abda0e699","3df03987eb9af38b65b65ace91fa8400e2f9081c"],["P196.Agent107FoldedTransducer.Agent107TransducerPath","olean",505216,"677d5bafd442a9d3bcec311ab38a0bd2431a7e16c6f5054b9377ef28b233560d","1c7d1356cdfb7b3c223c9b3fbe54497d235596ae"],["P196.Agent107FoldedTransducer.Agent107TransducerPath","lean",7538,"9ac8ba4160445966507951b6f3d2d5b5c4bae6af12d4c87d2f6ecb8ac170614b","c7405852744dc641967344df5da46c808046bad2"],["P196.Agent107FoldedTransducer.Agent107TransducerOutput","olean",749376,"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b","d0f0c92c2e96705e6774a7e4051640fc63fe3a1b"],["P196.Agent107FoldedTransducer.Agent107TransducerOutput","lean",7671,"8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26","377db9fe9000bb12d373e543c10f0dbcbd52c2d7"],["P196.Foundations.ActualWordBridge","olean",706744,"7eae1e0d1e1f405eb792553844bc03a61977aa05b853b40e957a8126466aa788","08b056b99a9bf4e6b6c6837936b5df2d6409d259"],["P196.Foundations.ActualWordBridge","lean",12769,"2f06b70f2d71f8e13a2257cb0b710a89ff800649b8e28ac46c2a8ada8e663581","daed5fdbdc45dcbb4545d1c333c11e64b3d614e8"],["P196.Foundations.PrefixSemantics","olean",506352,"0e09e64d6e32196595804c913707ab2e8ece195ce69fe0ed32ce4389983f5df9","248982f97e6a095eeda237c14db2086f444573a3"],["P196.Foundations.PrefixSemantics","lean",6995,"baed6647583b0e4e511fa516024cd85f37bb83ebbcc600795b64af750db25f05","8c62bf129a126293e4710a854640b06bc1dae244"],["P196.Foundations.IncomingCarry","olean",642584,"ad5ab8b90a47e3979698ea02c55645ec9dc164616c9a18b28df4247157a3ff65","357cd687dd21762da7fb22929ebe8c046d230a17"],["P196.Foundations.IncomingCarry","lean",10771,"eb64f794e7aaa4aee35069be48cb483331fffff91523945942a082834e49fa1a","a0f718d9bb254a6c075c0a60ee1b4a617b0a64a8"],["P196.Foundations.Agent1RepeatedBlock","olean",136672,"23cc517a50ea88ed0293d47ef79a75f7724d5c47de8b811b6291ce56f9716e60","254b7a4883389d1196583c0da53e879670131f1b"],["P196.Foundations.Agent1RepeatedBlock","lean",4028,"a962ec896a3e3982a24733bff761ae9a3ef466a40d807db4af885ba1538db8b1","364b2f0a2c3ca5395462c9543350d2ab23da578c"],["P196.Foundations.Agent1RepeatedBlockContext","olean",143304,"3e1aed050ed0be4d24ea97b86c763de899534d6b187d0ba5d5463bcba5c8e891","33cf3d647da12bb765acb1b864b397b256d0a3d1"],["P196.Foundations.Agent1RepeatedBlockContext","lean",5943,"62ba7140558a080351d4b581367c5209e454fac1867c2a025f30af63cb6bdf09","fd4fde2e48afd9c8ce94815a15eabe7acf9c3b96"],["P196.Foundations.Agent1PeriodicDigits","olean",152768,"7c6f337807ef146e55f95bafafec74033d24c385458f217e03b1cf0ab4776b1b","535fdc33b89d3d192e6e9cd4e6387e64e0cf2177"],["P196.Foundations.Agent1PeriodicDigits","lean",5448,"18cdbc88d6f7a50d692ae4037c7ede5b7c9595829b1d10188e38d2ea06caf068","8aa90f2427755b4530edac4b9be07824fa2c180f"],["P196.Foundations.Agent1PeriodicSlices","olean",47600,"f84f11c434878f5ca23bfe6db9eab86c220d1657a59d3727c26b9c4b8d234dfb","e89e1121c2233ba0e4ca32785ff0c0154ca97606"],["P196.Foundations.Agent1PeriodicSlices","lean",1345,"4ba4818dfe78505e585a1e9b1b8c284e8e90a00e043ab04d949ab4b542ac861e","f4d375467f782e216020ee51c98e15f27c4b4e70"],["P196.Foundations.Agent1PeriodicGuard","olean",522192,"277c1898faf06dbdc170820003274ecad1c6e351c89ac55e220b5f025b16335e","67f85b8efdb6e3793754e995ea3a2b2f6d53836b"],["P196.Foundations.Agent1PeriodicGuard","lean",13043,"9db647a92b1e761fae883acca1d8f59a232b988173b61e2369cff129233e6bb8","e629b568ceb2eba42ac542aafb695b2c3687dae3"],["P196.Foundations.Agent1PeriodicGuardFacts","olean",104256,"5156345022d6bfd526d27af57d1a86d6173378596bbfc56d0966c4b082fee39b","d5e0b9fe9eab1d47bdbbe3f716658822bbdfd252"],["P196.Foundations.Agent1PeriodicGuardFacts","lean",3033,"b88a21fc2ac34d4c57f882eb182e5abe93b68ba3948c456164c73803ac751f7d","af839b1c47268ca9d11af5a1972191c2a0c71257"],["P196.Foundations.Agent1PeriodicOuterStrip","olean",176232,"8d1bc0706b50a2060be03a007804770c12aa7a68f28c8e8c4f34b2cf30e415f4","f6536197fbc9cbadecd37596d71aa34d9ead8e59"],["P196.Foundations.Agent1PeriodicOuterStrip","lean",4624,"560d73150c131ce9f1ae8139d11ed78d3d744a2b1b7fb258bb96c86ec1520af8","903d60e469214a2ee7fbfc94c6dd7b66be7e2708"],["P196.Foundations.Agent1PeriodicCenterStrip","olean",347824,"b205be4b07323bc46a9c34d94b71269b66584d7e514684691076de050fa75f3c","5fb5dc2c4e8f35f226f5da2023a847349da1abb5"],["P196.Foundations.Agent1PeriodicCenterStrip","lean",8786,"68e10753efaa42a2788c0a343151c64a233e10e8be2d3d69bf86e55fa754576e","e028e0626d261f08efe44e03bdd4b9630d821e79"],["P196.Foundations.Agent1PeriodicQuotient","olean",290312,"8712c3a23d68f63a833f22e53967b826ed646c66dc83251a64b81eea0f608a84","a04bc46b15c17da12e8f3af06eaa4712ac4fba65"],["P196.Foundations.Agent1PeriodicQuotient","lean",6526,"b8083288e72a5bb04b33b85383bf7901b5002da1824ccde6efbf7e1c774a0694","8c64cc4a07b245f880cd51532394f636b720eb4e"],["P196.Foundations.Agent1PeriodicParity","olean",190384,"eaad6bb494142908e00b96c35bbe59210d25461ca941b6da207ee0e29bcb686e","aae301f660825e4ad59272045e0fe5650d6dbac5"],["P196.Foundations.Agent1PeriodicParity","lean",3651,"2d9133eca200b8854b0d228f6d300d53b4e25b4ee29469467978357bc64a13b8","2542cdc1a4b85e482df7ef1a2dc437bea7710e44"],["P196.Foundations.Agent1PeriodicPositivity","olean",108000,"1662ee83038eccbaa0b61b2252b80b9d03f1c3e41a0393e344c505c5749a8514","d0bf63aea171d25e58e3a4e82f4aee062c706238"],["P196.Foundations.Agent1PeriodicPositivity","lean",3416,"6f0b5ccea81716bf724771e7b184c536a0b22281afe0f00bfb9e7d283b4dd482","dacd26954bfc6ddb6d6c8033818c197786e9a08b"],["P196.Foundations.Agent1PeriodicValidity","olean",66384,"f659928dcdf797683f6df8d0cbe43dd2d514f520ba6234a6b98fd1a24225ac74","945f0fcde69ae89d35bcd298b1743bdc0cd0946a"],["P196.Foundations.Agent1PeriodicValidity","lean",3397,"017f97a0d855b6d3a6ead01b30abaaf7344d4772bfabce8b41a8b8a72802dfbb","2f9a0a1c8bdf9e75faffe288691390547475175c"],["P196.Foundations.Agent1PeriodicZeroPeriod","olean",95592,"2b25a49687312d04898c124e35aefa57c7130489067cf7fd957d6bb286bdeb66","d41ec3ac03dbb474e07c51941a476b30c35ac128"],["P196.Foundations.Agent1PeriodicZeroPeriod","lean",3091,"72dc72a078d09875410216f9e56ad84f77e4d05034e9d4942fc25f3d9e24a370","dd3163b2bca1b767dcbfeb61e1f318e175d63d5c"],["P196.Foundations.Agent1PeriodicZeroNumeric","olean",256656,"fd1c1a3d82d0ed154a29531339604aaab825fe1bbe9ed4b59bd35c272fb220f4","6f79d328fd99bdfe2933640a8b6f4d2a4501a06a"],["P196.Foundations.Agent1PeriodicZeroNumeric","lean",6662,"e0efb5850d196bd5b91fc9d7536c767ddad03d23a8292f9e0ba5612f0eb30d0f","fc7a02c6dd336e28780ef8067cac74d4e0719f72"],["P196.Drafts.Agent3TwoHistory.InverseFibers","olean",1151648,"8215bf2a1e8e5f0c0bcc82d5a7e615ff22fbf9d891bffb8cf210799bf4c32a55","91c37ec2087b1072d6a35d9370c725bfc1f6d90f"],["P196.Drafts.Agent3TwoHistory.InverseFibers","lean",8676,"64f4fa5df54d9365b1b3706eceeab3d3f358eb1040a95e3057ac4d9f82806b70","cade8ace6359fe8246a29ec781859e3a39b00e11"],["P196.Drafts.Agent3PrefixContraction.PathCounts","olean",503736,"446cfabbe015829a29edef1a05057f4dffd6d7186d329fc6b81ce81e6c205315","192cabfd052c21dfb678a89030589883074727d5"],["P196.Drafts.Agent3PrefixContraction.PathCounts","lean",6345,"097bca055334f0e4e9f787dd6d4830347a5c53250e06a1ed06a2d1ebaa981919","c78a085954024374a280d0208e5cbdfc90294ff8"],["P196.Drafts.Agent3TwoHistory.WordBridge","olean",401544,"69421a532b29ab69db3e1c10fecc01276895f18996d23835c506eed1dfe9ed4b","60f690c34455cd8acd329b4922db9403616ac36d"],["P196.Drafts.Agent3TwoHistory.WordBridge","lean",6648,"1401131cf20bc9edf05af6f28f32fa3dcc83e17bf7660b3a403a8be184ac8659","ffee0ee11a31bd7dd5535b4aa836bf65f2e70e60"],["P196.Drafts.Agent3TwoHistory.ActualWords","olean",184968,"54b7444874fb2cb0e4a4b66cce2802a5a00616369b85fa4c3c28cc7937657d5f","7e4d3626233b7670195c6b78935c3da289f26a34"],["P196.Drafts.Agent3TwoHistory.ActualWords","lean",6928,"4a056f922be8fd956964b7fc4c7b25874d9b13e94a2cf656249c59b3a65acfe7","3318794bf1e18f00f9044769091b6a2352852757"],["P196.Drafts.Agent7OddNooverflowFibers.SharpMaximum","olean",206312,"937cf48c1fb5b5e15dfecc11646c6a3483e38ad5b8c9050ee24a7941b21a0986","33295c729694eefa65fce624bc781d4696770f60"],["P196.Drafts.Agent7OddNooverflowFibers.SharpMaximum","lean",6474,"880a2f15faa44acf77c959410593584ef0408fe01a0a95c04237ff9841ef9607","d90827a91d4ffb02a2939baa630dd90c20e4a2bb"],["P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonDefinitions","olean",39000,"74c101e4b992fc4d81daaa3f2078a2b5e27c1ae81760aaed25bd6086679972fd","a034c02ac6e1e194086596aa3936d29dcc3e45da"],["P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonDefinitions","lean",928,"20a436bd44160db519416b0159221191181972279a90911ce2c39dc592b3f85f","af8b74ff7afb769c7b6226baf379059de947c9af"],["P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonCounts","olean",219992,"82b84fb141d7fb0a4658a2b7ae2c2a73735102ef2808c72ea132d285c3a4d4e0","fa9a5ef93519255848269765874663b6e4f270e3"],["P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonCounts","lean",4823,"dd9902f449c5ed2be99227a2450aae86b42253f364dce93dceee81bfa4cc41b8","55f59e09be077a570b5ddef208f7eb61610e063b"],["P196.Direct196Overflow.RegularFullOddOverflow","olean",608880,"49a4d954d2fb32e636ffce559dd2e069d7bec6fdec765ab8eb37c335cdaaf9fa","4fe36876b4b40198d1ad03d6bb107caa4258ee09"],["P196.Direct196Overflow.RegularFullOddOverflow","lean",15304,"c1e1d1d3c4f93f515e7f56d60123df43b4378ec5e44e647344d1358525a96cd3","9e4e2f73d24dc496461bbabab084438973f8239c"],["P196.Direct196Overflow.ReflectedANine","olean",435920,"6e1769697714212f9e32d0ac8cfc9cb196baefd574d96de05c412005c0d1bf6b","619250c6ccf5cfd35b7c2e3c8b5261964704c2fd"],["P196.Direct196Overflow.ReflectedANine","lean",9454,"7c62adb7a89233b94c5575e624727279862a5d150471f973ee5a0ead79350233","619dd802051287da6f72909fbbdb59f57399f4ca"],["P196.Direct196Overflow.ReflectedANineActual","olean",495864,"7c08e95446be4ff062f16f807bafe6bb97be5372fa1c4ef28696fefa08e14b91","e04007826d69a240ccd246875d2eccb1a92d1186"],["P196.Direct196Overflow.ReflectedANineActual","lean",7672,"b29968a830a5f7131d5a0033683a7664b3124bfe5e598e521a18c2f42b2f14a5","71a5e49b23ae85921257c72c6fc6b91b5a390369"],["P196.Direct196Overflow.RegularQuotient","olean",60152,"00051f99a70dfe56f92ca387945a47385c5aaed144cfa0822c51b258f2862ff5","67434078407d9fe58516b91877c077b3b39af26a"],["P196.Direct196Overflow.RegularQuotient","lean",1895,"3d9cf22c5effa899fb34c1bc7670ea38465c9a275e739c76ea94793a16bb34d2","bc5322b7d84d72adc8ad1ae069affb92bc3c00ae"],["P196.Direct196Overflow.RegularPrefixGuard","olean",339888,"babdf045d9e1119d855c71a70e4dc6ba68b35600650b0212d0a24fd881089e9b","5e0311756aad5c0b6f1c5eb8f8b4c868f61d338f"],["P196.Direct196Overflow.RegularPrefixGuard","lean",7253,"f354ec4d00c5f9b9396e3f03290e09f25144288f90e00aad1429411af2507195","7a1f0339fd7dd0f654ca503a9aa8f86a3a7d1671"],["P196.Direct196Overflow.ReflectedANineGuarded","olean",259728,"290295c8ff063b44ea55dfe3544de58d3bf80d795ffdfddbafedc1a061f78725","a311e67bd661b9790f1f5e2ef90e81385705cc1c"],["P196.Direct196Overflow.ReflectedANineGuarded","lean",4431,"3f9cbf624895cfbd3bad9e6618af3aa76b1a803c79b0312678c0e15114a36149","002328aee7c0cc917604e85d0d59c9ccb12a908f"],["P196.Direct196Overflow.ReflectedANineEntrance","olean",629600,"b78dad6d47cc54bfadc808e471c18fac0b9e51abecd60c54af8826b7cf2ac23b","bcd15c294d638e1e8cd3769759206e495e4407f5"],["P196.Direct196Overflow.ReflectedANineEntrance","lean",9150,"87db875326a964e7f021b8d4db3b64087c2f63cd297c49d2f4baad523b0d6a93","68e4ea4e1328b9981d4ecc33afef35b00a630db2"],["P196.Direct196Overflow.AOddSourceExclusion","olean",624760,"5d59bd99efeb0d533a4f97e6d74dd4731e4bfc16ce00feb0f088798e25ccac8d","c61ad5bf98ae20c69c3aabc741cb983caa2a684b"],["P196.Direct196Overflow.AOddSourceExclusion","lean",5661,"3cbe475b9ed4aa1763824655d4c553733cb28d2bb1efd5230d61bb8c8acf2e56","0ec5c9cebdc5245cf00735078c852423dd8d0202"],["P196.Direct196Overflow.AFirstHitReducedCoverage","olean",130600,"dcad3d1d050e24e807446fb82105d393da2a0b3b3c315069069e04fdb792ebc7","f154670ec776fc90854130db0520c5c2a4310443"],["P196.Direct196Overflow.AFirstHitReducedCoverage","lean",2174,"7ab338110d0d4903709eb206adc1488f64dd21fafff2dfb7c4fd5eb529104c4d","3abf5717848731b095a80a6dbce7b8c4a6a16012"],["P196.Direct196Nongrowth.FirstHitReduction","olean",148168,"2bcb1cda8591f27c6d219ab4904bd582fd1bc53a490469c40dfb14e5c4fdf1a7","d9bce302673d47c4fb54021fb98dbc4301026015"],["P196.Direct196Nongrowth.FirstHitReduction","lean",6827,"e13de0fd567ab9111b38251e0f81d098f80cede41fc4c389dec2a5662df189ac","0551f3f099748949f28cbc45284078fb1386d64c"],["P196.Agent1PeriodicEighteenReturn.RunAncestry","olean",2222712,"172e717a0ebb6af04ff14634b727a95867a9973236606f6b6bdc4ea2ff291cf2","876ded355796618af09c8498f39eb8cfac99e329"],["P196.Agent1PeriodicEighteenReturn.RunAncestry","lean",17578,"d3728fa7a54007de9d698a5810fb4e5275215f438595c6510e2bbaab50eb7781","e962bc91dc4abe707ccd890944ea0ca3c37cf6e4"],["P196.Drafts.Agent7RunPopulationRenewal.AncestryExtinction","olean",742080,"17b00d849a34335b2541e5db2f14c9e94662337a6d52d3d7bb2dc6ed16b0ccb5","29b138f293dc66a28782b92b78ee9b7b366d7bf9"],["P196.Drafts.Agent7RunPopulationRenewal.AncestryExtinction","lean",9945,"15e70b7f0854c6b177d3070d3da49edbac008e652d73edb2911849d30506fe6f","1de203a4645964d8c4d8db48cb295837cb245f98"],["P196.PaperLowCenters.Step","olean",934616,"9ac94bf64a671f64d1a0f44166d042a216ef28b5f1a1fca94cbf51ba088cca4d","7a6a54c0f0087d5d4f01c2272fe53d17b956f35f"],["P196.PaperLowCenters.Step","lean",5378,"cfce0ae4037f852fbe3f94718526661d62af9a45c219247cd29665fd5bb8a5b5","3908fdd6facd58c9ac59d2e2aaa4addaef129a5b"],["P196.PaperLowCenters.CentralAncestry","olean",923448,"b344bd388b262290b5cbd4580596261a00336db3aa33e97d474b203f624506d1","ed5bd57772f4403e82366e379ec886f3fb5c7e2a"],["P196.PaperLowCenters.CentralAncestry","lean",7078,"66a39560cc1b070dfccce9b1b0588af67d443985d25d45bf39c627b1beec4063","d1aac84ee2990c86dce170bbdb0cf1fc1c87196d"],["P196.PaperLowCenters.Recurrence","olean",310008,"9556975016fccd5310fbd432f870db9368232ed84aea2ee2760c47f32f52a0c5","604e243756ec325bb62df07aff6d6fee3f8e7f24"],["P196.PaperLowCenters.Recurrence","lean",5245,"382127637148782da3da25fb12a23d562f05c8c7d8a953a32906a0e07edc8458","990a8fb2d1ca82c735031f869394eb152cae7f45"],["P196.PaperLowCenters.Quantitative","olean",1659464,"226daa331097a5f3888d4459e7245a4a753253ceb4c314a73a4b14ddec54ade4","9aa57571f48cc07e0b770b687e9b5f7c670c652d"],["P196.PaperLowCenters.Quantitative","lean",12589,"e3312bf9160fee0ffe5268a35a9de45fd4393ddfd72fb5046f68398df4bb258a","c68f449131f0a6484fbbce0dcb67652d1d8310eb"],["P196.Direct196Nongrowth.LastGrowthWindow","olean",663872,"605e708d882f23960e13250547d676f9e99f3fa61668c8efc312f4013c2f6c03","b7165e4c35ebb78d36615f09e0bd88672c1d61c2"],["P196.Direct196Nongrowth.LastGrowthWindow","lean",7996,"6d8340ae1303803189674fde087e88a4033c05a8013d70e48c107fbf7d486204","7d9be815dd96bda7a0cb46f01ec69411ca007a05"],["P196.Direct196Nongrowth.GlobalFrontier","olean",371952,"708d2e35b6bfce9f1f37d03eb764582ff46f3974da9d3557c1b55aaff9b712f3","6185c9f0e11f2d069b026f9263603dc599c03258"],["P196.Direct196Nongrowth.GlobalFrontier","lean",8935,"38f5b19db4e5389a63420efbf47f20a59db02ab1aab909b35c86de5aae954933","ed4adfb2c46fa337ae2a98333c2db63eb63d06c8"],["P196.Direct196Nongrowth.Scalar","olean",1104368,"298ead360748d62d012732f1a92b3c37d531aec0df83ef4f2a330393b20cfb2f","50d19efbc4270fe1de11caf90a194e30cfb82931"],["P196.Direct196Nongrowth.Scalar","lean",2893,"b7d1b6d4c2ecd7e5d6b9d4ac57d1843a04691fc4f50fd58e34a63bad3d3f2d0f","2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c"],["P196.Direct196Nongrowth.Profiles","olean",101816,"55688a8faa9d431cc4850a48167e214642ffde6d3aa06872451616992a6a1aef","eadb97e4d5cfc568e333d4e89d7bb85bc3d57ab4"],["P196.Direct196Nongrowth.Profiles","lean",3701,"5c9d42ea30d9b9b4662ddd11aabc5808f5b8465ba1db2c18d28eae42878d9304","f9daf7ce3824a29fc05cf2717100513d73b22a3e"],["P196.Direct196Nongrowth.Double","olean",659592,"dbb8d8b824abd95dea3ed927db964dc9ffac355ef1ebaed380f2184dd9003a43","47717a2bc562621c2c786228ae5340cf0f3557d3"],["P196.Direct196Nongrowth.Double","lean",1556,"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","a10df83304707039c299ff7737d31a057e5f1749"],["P196.Direct196Nongrowth.DoubleProfiles","olean",83904,"c848d36d3f1986016a46e14c42fa63c0a2ab597c5631d1ecb1553e2866a1de0c","c9871469f15c7c303806943716ab2ba9f7df3018"],["P196.Direct196Nongrowth.DoubleProfiles","lean",2422,"72ae2e7bb2a6491aa3eb7faacf80aabbc4e2089a2acbf24498c6b9f78c70a5ca","accf96a46f17d80fb113dfd74508d932923a4f96"],["P196.Direct196Nongrowth.Actual","olean",90104,"a1910825f66dd5d64283ec9669558c8e909d8d091992982689a953d78eb7cdf3","656524fa5a9519716caf595978fb3dd1cd0da5e6"],["P196.Direct196Nongrowth.Actual","lean",5790,"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69","f22fe956ff1c49f4722807ddcdb9cbf693225bbd"],["P196.Direct196Nongrowth.ProfiledFrontier","olean",296992,"18d917c420714b8ee0201dadd6ec4159294a00d57242d95ec130de24aecb900f","42928a241820c1b2c253944c35a40240e091119c"],["P196.Direct196Nongrowth.ProfiledFrontier","lean",7816,"aa03a99b7e45e7118f2833da84d28e1e51131da48b5c063caff7fc91e8cda259","89eb26fecc9c71df48e497f8afebc68a1618f818"],["P196.Direct196Nongrowth.ActualTwo","olean",95272,"a72a54033840217067c7158d3a6e6caecabc62823be2d95ee07dfabad1d71540","594cf5a7d0b4e596b2c2ef85480ceeadcd2e6338"],["P196.Direct196Nongrowth.ActualTwo","lean",2423,"5436eeb6fc7f656e75de1e42372237c5bbb4af343070389b363f69c32508e7e5","dc2563d45cc0db18761025adc9c0846904f7533c"],["P196.Direct196Nongrowth.Triple","olean",179520,"697eed3668cb4506911d51504f579d030959f370e91ef4f45b9d22082bea1705","38152ea0007b071e9b5a804e37b62c57f04e5a50"],["P196.Direct196Nongrowth.Triple","lean",2699,"645e3083b528e40b10d591c3380c97842be105b0f6dfc545d8a1111ffa8208e4","34773f12a6445a6dbca4e32ff34e6289a29ef374"],["P196.Direct196Nongrowth.TripleProfiles","olean",99408,"4ebd6d30cd23d02fc53768fdf811c00fb9fa3c726e3c690355c6a4856c671dba","7bfd17df78a9f6584dae8403bc7d6300045ffc77"],["P196.Direct196Nongrowth.TripleProfiles","lean",3583,"52ab16942165a7018f5ee518aa9735e1bb6b770cd42c6e9652d054a532e14c31","90a6e21e54e6f9b26c8bad1bedf72126bef00660"],["P196.Direct196Nongrowth.ActualFour","olean",73032,"570e2a7df2f9c602478ac93f8520b1e6900a934c3b1b70c02546d25c5b1a87fe","7704cec9ad0e9fc19178983905638cdb2457dbfc"],["P196.Direct196Nongrowth.ActualFour","lean",4668,"70cc14413a2f3ef7e512f6ff32e7befb3ba053b093ff609a2f27880d0955d654","ce9cf915a75e816df6c53d6f1b162cf02d1fa8fb"],["P196.Direct196Nongrowth.FullProfiledFrontier","olean",302312,"7395463dc52bbac65d64a1fdc5f23f8152f193bcdeda4c090a07a13f4bdc8c07","a95df8179c238001a934b501603f8d1815911ff7"],["P196.Direct196Nongrowth.FullProfiledFrontier","lean",6410,"4cd48def7a9bfd0729280b83f943d33dddbfe75f5c15e7d626efe8d69f1747d0","3a2a6b8b7cb60ae8e0d67324c0642404c1b7a595"],["P196.Direct196Nongrowth.FourEntry","olean",412600,"f26659350aa439f6f7bbc562b73ce4750d73b238a5e1af3e178685727bb95bfd","35ad2af272c2eebc5c39bea2c0f6af34eb691972"],["P196.Direct196Nongrowth.FourEntry","lean",2889,"636ae2303e3628138d9b34ad50ff1ced55fa32fb8c91c54d860a85884fa9e461","d7b1ee753b4a12cf5e57155494f9fbae0475ff82"],["P196.Direct196Nongrowth.FourEntrySecond","olean",426280,"fb10bac63bd809a74022ac0578b8a9299ba0b51596af626f23665ef33353276d","971b485c78035c0a4e0d6db0b81287fafc8fcbb9"],["P196.Direct196Nongrowth.FourEntrySecond","lean",3136,"bad6187fc2a2e37c391628ea082287211f3fa70a8d39bded09cdb92cd5e84fba","5e0285e18b3f2cb77075a7e7d4426bdfbd172fd5"],["P196.Direct196Nongrowth.FourEntryPrevious","olean",791800,"3f12ee3574bbb1c44c71a5d0e75c445ed544cc8e6a77f8f81abec636abff3f84","c40929892cfda4e9452347ffb93f6402ce566b84"],["P196.Direct196Nongrowth.FourEntryPrevious","lean",7296,"e54474dbee98b018391c0ff02dadff5ec6a147f081a2a0b5292cde0ddc4fd18e","ac31fe0b470c0ee998f207de36ea01a84e896551"],["P196.Actual196NongrowthAdjacency.Basic","olean",398560,"261ea9044c0aa256a63dd7a5d4b6ff889b7a1bd0f99e8a97fefdff2d4a0f6962","1eb4a5b4b8f309fd339eb9a3ad09ede78314ba7a"],["P196.Actual196NongrowthAdjacency.Basic","lean",5606,"8bfd3e28e997b176a6c9a9d0a07db6591beab28f74b6d304f1f1781c94182e2f","b790817033e49fc44fb7792bc4dd4ca79a786bcd"],["P196.Actual196NongrowthAdjacency.Profiles","olean",278000,"6cc777bcb4d3fa84844b0d671830d0d9a449eb95fd324dd1124acfcd39e1061d","fb2344efa982c91b276955e5cec67cf83d5a11f2"],["P196.Actual196NongrowthAdjacency.Profiles","lean",8069,"b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52","f9cedf58d7cd1875faebee56400506157d48dd77"],["P196.Direct196Nongrowth.TripleProduct","olean",307840,"2b3bbecdd1d702daff77868e3d2accc9ff286846fc8800e8dbb4df3e86c63723","7ce9547a3792b246117184d08b76e40271754fbc"],["P196.Direct196Nongrowth.TripleProduct","lean",8419,"4c58249213de9de1cca815ef3ed2b160a01b13a60087295feb7356062b85d13b","a076f9af8b30d61367b1bdf8b9204eb32411865a"],["P196.Direct196Nongrowth.TripleProductConstraints","olean",71056,"ec7c90b3d17ac8f929c02e96541771c4f34f515bb42c461057f1b83dda4b18da","fea0662059ef190fac2b3ef77ad123bc595d2746"],["P196.Direct196Nongrowth.TripleProductConstraints","lean",2441,"095e2525f7611c2c2dff514bc3989bf0bade7b93b9d1825fc259eee665722846","ec6550843e9a40203cebd51c7f16063072a0221a"],["P196.Direct196Nongrowth.TripleProductProfiles","olean",212048,"9c33579f3575925ce04ac01c3a937e562300616f502a5bac5e26d0601fb62cd3","cc48d5db6411189e0f5a026f77c15b96f2496459"],["P196.Direct196Nongrowth.TripleProductProfiles","lean",12172,"c626c6f58b65b5d41cec0f187c1fdcf2e29c44001cb0932ec72369c3e4237a92","e020e8c1cb4cfd2df9b2511d21ab009519edffff"],["P196.Direct196Nongrowth.FourEntryStrong","olean",184984,"f571bab4251095e361f5c608bac7ea3ca651018a73c1c3f02c4b5f20979a24a8","955dedcb37c069c7d03b4d04755d55ac1f09285a"],["P196.Direct196Nongrowth.FourEntryStrong","lean",5283,"c4da94babdca3fe488801515cfd85357961e8ac2d06a39c4f96fb50573483d4b","bb16462e2bd517e0c4c0b958cdc9bf845ee50ede"],["P196.Direct196Nongrowth.KFourPositiveSecondCore","lean",20606,"1b9ebd6d42b6e59b858b4f11ccfb9d3b937e525c4eede67cfba9057051a9cf36","3a2cdec617ec3d80c0cf70760a53f3d86fb75702"],["P196.Direct196Nongrowth.KFourPositiveSecondCore","olean",4450624,"db1b4079a21ee062983b41da6706e725b903b94a9b99c46786fc0fbde93bef0e","70805fdc675018bb5b68156c7b3e1443f02f00f9"],["P196.Direct196Nongrowth.KFourPositiveContinuationCore","lean",22663,"ea38cfcdeb22519e602151e78549361be98d74553a8d2db90b3d3e3589b63414","60ef41fd856554d0ac94b81a75aea78b3cb091f2"],["P196.Direct196Nongrowth.KFourPositiveContinuationCore","olean",2972888,"2010637142eec3addbb9398ba47ff49a52f6c97aa23bbd926f1e0ae1ddbc8f71","a2a001bba3a477421718998d943e40df16a4affa"],["P196.Direct196Nongrowth.KFourUnitFourPositiveInteriorCore","lean",8535,"d5f005a02a943b5d12acc92a51bb8606fbae9500957509c7fc8595709ded3679","e3ac81c800e60b83832e2bb68d4a7a4623568107"],["P196.Direct196Nongrowth.KFourUnitFourPositiveInteriorCore","olean",805984,"2dea62ceeb093b074925901767123bbd7e7f66cfde7717bef98e4aae05c275f6","786122d5802abed259ce8933d3d4c1c20617ce9c"],["P196.Direct196Nongrowth.KFourPositiveResetCore","lean",11819,"0925c62c2eb1f5afb7a0d156afa1470b6b3f5d72e43a9bbe291a01b1df2b246b","54ea71f347bb3317708f6ffc9bbe8d0ed1ed35b2"],["P196.Direct196Nongrowth.KFourPositiveResetCore","olean",1182432,"0c08682e47c2e9b87172e097fe4265a3a1334f46124e78c51cb29a19e81f05a7","6a6efb554a313e509b7c40903458df3c53381adc"],["P196.Direct196Nongrowth.KFourPositiveQuartetCore","lean",23680,"0b76e951c8694d1e3f43fa073cb1d18b8a82f16d6f785b9253e715bd932d6032","36c3545370586f4d11e96d2898415c9e3ec4649a"],["P196.Direct196Nongrowth.KFourPositiveQuartetCore","olean",3417568,"9c1213bd0ec104d8698316a01fc58ea28ae41ecd38fd2c8231107aa25486b739","2aa3adce2aa1dd9829f8164bb87b53f3fe4e1713"],["P196.Direct196Nongrowth.KFourPositiveExitResetCore","lean",7758,"9695ee68c741f9a5fedda71feeb8fd90f01c3155319e68e86a5db5175b20c54d","fd2825557fb2c8b9f2ca9221a6135e7e25314335"],["P196.Direct196Nongrowth.KFourPositiveExitResetCore","olean",621576,"47aee97ea618bc0ce70d3da692539f647f36093cf3ab5b310c0d4101d04f3f0d","e5f9f24136c52de0a5999d4bae68bee78e56b8c9"],["P196.Direct196Nongrowth.KFourUnitFourRetainedIncomingPorts","lean",2639,"56633826ac56d14dc6876baafd2c209e5d86e6ffa384c6f758176405503bd54b","43246b962e2e530443253d601af863d57bd6a5fe"],["P196.Direct196Nongrowth.KFourUnitFourRetainedIncomingPorts","olean",36008,"be7754f573f90e21d3fac5c3c7d3f6a13709f3282fe126fdc70aea5c32f06644","1552146068d8e73799c8e6812905ccbcb9a0d56e"]]''')
FIXED_PREFIX_ADMISSIONS = {"P196.Direct196Nongrowth.KFourUnitFourRetainedIncomingPorts":"cb0fed3f9f66d56286a9002861a78042098785ac"}
FIXED_LIMITS = {"whole_seconds":231.53435250099994,"reserve_seconds":30,"proof_stage_wall_seconds":180,"proof_cpu_seconds":180,"tooling_wall_seconds":240,"rss_bytes":3221225472,"address_space_bytes":8589934592,"stack_bytes":67108864,"output_bytes":8388608,"threads":1}
PRIOR_ENCLOSING_SECONDS = 488.46564749900006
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
    require(manifest["task"] == {"taskId": TASK, "owner": EXPECTED_OWNER, "agentNumber": EXPECTED_AGENT},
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
    require(fixed == FIXED_TARGETS, "Fixed age-to-repaired-PI source/audit contract changed")
    require(manifest["source"] == manifest["targets"][-1]["source"] and
            manifest["audit"] == manifest["targets"][-1]["audit"], "Terminal target pin changed")
    provider_bindings = [[r["module"], r["extension"], r["expected"]["bytes"],
                          r["expected"]["sha256"], r["expected"]["git_blob"]]
                         for r in manifest["provider_routes"]]
    require(provider_bindings == FIXED_PROVIDER_BINDINGS, "Accepted provider byte closure changed")
    require(manifest["core_admission"] == "cb0fed3f9f66d56286a9002861a78042098785ac",
            "Admitted relocated ports supplier not selected")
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
    require(activation["expected_proof_stages"] == 6, "Wrong fixed batch stage count")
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
        require(claim["agentNumber"] == EXPECTED_AGENT and claim["owner"] == EXPECTED_OWNER, "Wrong principal")
        require(claim["taskId"] == TASK and claim["status"] == "active", "Wrong live claim")
        require(claim["fence"] == self.activation["fence"] == 0, "Wrong fence")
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
        require(len(required) == 346 and all(r["transport"]["kind"] ==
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
        require(value["provider_count"] == 173 and value["provider_file_count"] == 346 and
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
        require(len(restored) == 346 and len({r["module"] for r in restored}) == 173,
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
                  len(proof) == 6 and all(row["status"] == "PASS" for row in proof) and
                  len(targets) == 2 and all(
                      row["status"] == "THREE_GATES_PASS_PENDING_FINAL_INTEGRITY" and row["local_ack"]
                      for row in targets) and
                  len(self.runtime_records) == 1476 and not errors and self.remaining() > 0)
        self.report["native_acceptance"] = passed
        self.report["status"] = "PASS_TWO_MODULES_SIX_GATES_FINAL_INTEGRITY" if passed else "FAILED_OR_INCOMPLETE"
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
    raise RuntimeError("NONOPERATIVE_NO_GENUINE_CURRENT_AUTHORITY")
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
