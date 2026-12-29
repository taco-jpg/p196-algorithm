#!/usr/bin/env python3
"""Copy-only440 original36 proof input; exactly9 reviewed source targets are new."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy
from types import SimpleNamespace

CONTEXT_SHA = '50b0712e65891087881c52f98654d2c777a01af37c5eb25d702a5be3bfee41c9'
BASE439_SHA = '9c8cd2ab445ce2246a62e5516f3130c4ea658baf976450335fe140e932f481dc'
BASE438_SHA = 'e664f78571dd6a24e310e358d5f8192b8c123c9b20474e095185991b00713302'
BASE427_SHA = 'e5009b0cd389808fe15adec7bc28f798fb6c290c26391c3b5f1b804a924cf353'
BASE426_SHA = '31aabc1ce3a56bea01cafaac6dc6c8c4d67f0a84149108d3bdbeae4ea65a9cfe'
BASE425_SHA = '5762e7b3fb22fe0972477db01ce738f4f76b61a2af3069441a4f5937003682ca'
BASE424_SHA = 'aa6154ebedd27a14eb03252c5622bb45737ab33eb9ec73701b7bce4a9265d470'
BASE421_SHA = '7093f63017d63f1d10b736e520aa3b221f9801e595a0468cb23372e20f541a0f'
BASE420_SHA = '11f707b6365f2307702b574d81a709cbddd47bb43f56eec2435daa1bd84c8e5a'
BASE414_SHA = '95dac0a446cf110f4ca885bf0185dc1f52d307789ad40199c92d43e209365e95'
BASE412_SHA = 'eb35c07cfd909cc944fca89dc71fce3f28820f5ff45633274a1c3ce117123593'
BASE411_SHA = 'ef978809a75c733ab6f4db664fbb23b14cf3e8171cb0b2a5b9f007f650f23959'
BASE409_SHA = '95fb368c271139df3ec5b00635c926baa6676414daa8567f06f36eaf6d5080bc'
BASE408_SHA = 'bf3ff0eb0e2821f9ca1b3c9149a39fac798abd468da66c7b78ff25f865d11b54'
BASE405_SHA = 'd670df52fdea9de399afc9c43c844dc96e2cefaf0c5343998fe14f67ead46ed8'
BASE404_SHA = 'a2b57e52d3d1c90a27aca3d9db6bceb8e3428391fca21a101d95d2b68bead307'
BASE398_SHA = 'd15a122c54e72899af458fc8a925ad32ad8fc2760c1ce286c762333b639a267b'
BASE393_SHA = '534a59d1f35960a5f0759cc2a38ea750dfc469ce3863ac59c5361d82bf5f6d97'
BASE390_SHA = 'f24e20458bb84d0db1b0a8fe170a7cda8b8d3d1a0ef04e91586207300176a48b'
BASE388_SHA = '3bab0545310af3572394a57b15e84fd66ceaebe53e30efefcb41949968aa4870'
BASE386_SHA = '5e7de3f2905f94d55594dbabaabec30e881a3b57c799cad5b0ecbf41019f7ffa'
BASE384_SHA = '0e2d9e192a621ab7ae6b9435b5997e08f95dd3c47dc4aa88b7b4272eb7166409'
BASE382_SHA = '4f27d416f51da3e8564d1bfbcb2f91817a5ecf5706fee94b73ab6797bcd74cff'
DUAL_HELPER_SHA = '2359b9d97eb6384cb037344d9406ae2a3fc02ae0e9f0831c6fee8ff7a54c9504'
BASE377_SHA = 'b5d849a12b060dfec05714f09bca7034aec1b72b1aa4ce8c08b027871e72c6a4'
BASE375_SHA = '8daf4dfae12e440ced9b8e3816d4e8ac04db398e0eef1920c0e7f978c6e381d8'
BASE373_SHA = '1a6039bc2ce26019b138fb6eb09b33b443a4bd6721c0e07b962c48175c94fc5a'
BASE369_SHA = '5d76ee2e33d6978cbe6f47d67155df196cd862161bd5dac3366be72426b65338'
BASE368_SHA = 'd6839e67b3e4fb7842b116e26c4a74d8b2152aae74abf81cf23bbf476c4d4a2b'
BASE367_SHA = 'c60524a06bab8b7a96f5c48d57f29141535cb6146bbe5745bf0d6760f714aa57'
BASE365_SHA = 'b6246d552b3b72c35a993e36fdfbc706dcb92693f8989016dc55149d55f75440'
BASE357_SHA = '97a840704c56196b9c4d086418610f413608a0942e0fe274a37ee5d38e25e5eb'
LOCAL_ENTRIES_SHA = '18435bd52a43948a16dcc5636478536b362b810b720da1ef9833f0ea4a5e23ec'
LOCAL_HELPER_SHA = 'f8947617e65084d9e3ef46f903dbb2192d73f6387a69fc8069570474d47a5be1'
BASE353_SHA = 'f59c74f55cfb167219aa182ef423a8c0ac45c2d573810512e8da7126dfd09851'
BASE349_SHA = '9e4df2ff5fc2569e2eaf58c19c877d9eb525e961b3a305fefb44e93c969286be'
BASE347_SHA = 'b4d30a6a907488c03af93a0033a916ea8b5c57d94198a5e039d5ebafd31a5ee0'
BASE342_SHA = 'fa8075c1972ef4ce91bbc7e64fa25c626f992bae49b3e96500310f43d5f208ee'
BASE335_SHA = '108ab58b2f68b65d2cd18720cf9aef326fa02c1fd8f16509aa663ef36ded0b49'
BASE337_SHA = '2172d0a72e0229b75548b3a901854df5d45cf1b18f6b770751611d6cb95540c1'
PROFILE334_SHA = '2d1c153593a73fbe5ce86c7d8a492b419b2c411c22cc988b485e7def8d7db19d'
BASE339_SHA = '973b829638005f8667fb473fd367f3ba01ff9ed7c2cc73b3a8a6971abdead273'
BASE334_SHA = 'd832ab794fcb99d366587e175d599682cb6ee20b6ffa1eba9de40a7250c72992'
BASE333_SHA = '96b83a7abd0b1c198cdb866af2d36c9e7918299d29bcaf9ffc1a19890634b295'
BASE331_SHA = 'e5daf1407ab13980c651c8be17964a8b0fdd589af8687d62c717a61eecb6cc06'
BASE330_SHA = '1fb07d73390b7ddb01845eef71c5eaced642f7405ab7ab16f4857c4f6cf96514'
BASE328_SHA = '00861ed13430a94ef1626f6c468d28128f4bf9188d477911e36245bf6e4bac51'
BASE326_SHA = '9915d36cb183b17e5e79cad1f194476cc0b884b0110dddf548c9582c53bad4fa'
BASE322_SHA = 'da96315cb3c8673b05a1ca15114779760c876715b3ab5590aaa5674c60ee70f7'
BASE_HELPER_SHA = '3c90f399c488a685edc9fce3fa4ef0ce8ccf4c374328ee7bf31eb8b4f96de2de'
PUBLISHER_SHA = "5ce21ea3b57ffc59f304f1af96964dcf836fc5f9969cbf519d83b210d5b78ab7"
ADJACENT_HELPER_SHA = '2a18f318e4a786f54bac1eb35f53ba2fd07eda28e3dd64ff54e4b98ac906d644'
RECOVERED6_INPUTS_SHA = 'b8ede8e7cc58423a3efa6fffe8e6828bc542ef161bd4da7a64076b2705af954d'
HISTORICAL_PUBLICATION_HELPER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
RECOVERED6_OUTPUT = '/home/runner/work/_temp/d13-query22-c0-fixed-remaining6-seventeen-zero-successor-source02-chain'
FROZEN49_INPUTS_SHA = '834b49d75db99b2f8d6af0c42c5dc0e4aef1df73c46a9d8f1c9c31d0ad324ff0'
FROZEN49_CALLER_SHA = '9e7a7f1018e10e516674201e381905cd7b33d32a156b5c246ac6cf58ba7bbd17'
FROZEN49_ENVELOPE_SHA = 'ef44b4c234ed75708d53f5b9bd0e2f2e3047da0029c6d8b75af45c040e32d01f'
FROZEN49_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-successor49-chain'
REMAINING46_INPUTS_SHA = '418cc409b7ed435f51504d51b04834d36fed9761f2d6dfbad2c4d6615f70a829'
REMAINING46_CALLER_SHA = 'f326061e0cb36a869a42fe7155f665db868d6c94b4c7443b065b4621d2730bf7'
REMAINING46_ENVELOPE_SHA = '081ffa1ee06eee22c3fa77a6c2912d3562b8827e1d602d2523ac664b51786b76'
REMAINING46_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining46-seventeen-one-source02-chain'
REMAINING45_INPUTS_SHA = 'f132b372c9d00237d13a51d87d020675f92372a2cc3e9aa3f6b24d6c7bc92a72'
REMAINING45_COUNT_API_SHA = 'cb1ab0d042cf00cb4b9cc7e4df82f63cf9401c8cc7ea106be9f74c3af1975c77'
REMAINING45_CALLER_SHA = '23900b455f44040d43e2594dddee22dbf7608fa9fa9ac989402d71063b7d08a3'
REMAINING45_ENVELOPE_SHA = 'f140db0557594261f1ee115e8681f23d5056ab2c362a854168d019ef340d8369'
REMAINING45_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining45-seventeen-one-depth-twelve-source02-chain'
REMAINING43_INPUTS_SHA = '9be4caf92710c91fbdd3664592003704d03e0800ef9bdd908b8bb8774dfa6780'
REMAINING43_CALLER_SHA = '7601f51f5831a47df3d306c98b0d699effda811eeefcb86254f2ed00fe474a01'
REMAINING43_ENVELOPE_SHA = '689b2d1b53deb6cb868696b1c09cfc79dd4980538358c0b72c20cd7979e9a133'
REMAINING43_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining43-late-seven-source02-chain'
REMAINING42_INPUTS_SHA = 'bbbb7460bc42b548459788448ecbe6a9b75515c986642f97ef1aa86070d4853d'
REMAINING42_CALLER_SHA = '847d804e5000e59cc928bb2af15058be82ef47de858ff7b07f48d1d08585d49f'
REMAINING42_ENVELOPE_SHA = '2f638537381bd01984895de7ce77a07c1c9b5d83ccfd64b0709abd50c5ee0bef'
REMAINING42_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining42-generic-fifteen-source03-control02-chain'
REMAINING40_INPUTS_SHA = 'c07fce78389d225e735ca7b6ade079c9ca21c52b8137167d09296d4e4788918d'
REMAINING40_CALLER_SHA = 'a1256a752919b771054e3fb529ea8d44a9100ab5ca8bd3dabc0a3fec14ba3ba6'
REMAINING40_ENVELOPE_SHA = '6f5df25902c4fbcaa3fd06758d730f47fb5bde6badcf3f8c2d983d3351fa38da'
REMAINING40_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining40-middle-seam-source02-chain'
PILOT_NINTH_INPUTS_SHA = '9b4623761d8882c75846c9dc5e9398f8b57ef6039d3a1da3e9adf0e3671739de'
PILOT_NINTH_CALLER_SHA = 'f6db3047917eeeea004d096f2df93b14599194870e093bec50fac5753f189c0b'
PILOT_NINTH_ENVELOPE_SHA = '86e3cc4e5f2183cc787ed9b2d23b8f34bb15cd0b4f2d4f74fa0fd95544f9b8db'
PILOT_NINTH_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-fourteen-ninth-tail-source03-pilot-chain'
REMAINING33_INPUTS_SHA = '02470466d9b607ad0405ba56b27d5c989f029a8356f29547ab69a7a8dd7b113a'
REMAINING33_CALLER_SHA = 'cdbc772e2fd758fabf978d107ebf2edbd90e5a5eac27378d2a889451dee64206'
REMAINING33_ENVELOPE_SHA = '7e06112a5f5babb7d4002af4a3d680659dd4a4c12b4afde82fedf750823e87f1'
REMAINING33_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining33-generic-ninth-tail-source03-chain'
PROFILE_PILOT_INPUTS_SHA = 'b40efbf455bf29889ef78837c5073f6b8143a3892454d94579c2f635d22926bb'
PROFILE_PILOT_CALLER_SHA = '08d5149034cb1f1bbfafb5f9bf89b88e9e0a8560fef29215bbb8d76d7c2d6362'
PROFILE_PILOT_ENVELOPE_SHA = '06cbf18486374f5b0e8b3e8ff212571adc8728ca924678db1edfa03180077d27'
PROFILE_PILOT_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-generic-seventeen-one-profile-source02-pilot-chain'
REMAINING29_INPUTS_SHA = '5816018bfdc7f6c3019bbc6a318038ca7be3582bbcf544c86b336e59bce5d005'
REMAINING29_CALLER_SHA = '7f0c5506caf46161f7af2a4765631bed8a36c91d0b99f1de6707f190b5ca9e20'
REMAINING29_ENVELOPE_SHA = 'ada273eb629380b62a32f549c889bad1ff5f13d292448853d7665dfbf43fc902'
REMAINING29_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining29-generic-seventeen-zero-source02-chain'
REMAINING28_INPUTS_SHA = 'd1312caef9331bcbb044f736ce3180a24f33d24769a76c5dece8cfb628ec88cb'
REMAINING28_CALLER_SHA = '97353a95ed961d080aa30ab8e46eafb7cb9549c6fdcfabf093838d14681196af'
REMAINING28_ENVELOPE_SHA = '0d4c525d2b8d4b1dfdedecd3950b6796952173c44511f734cbc6130dca074e0d'
REMAINING28_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining28-generic-seventeen-obstruction-source03-control02-chain'
FRESH16_INPUTS_SHA = "b81436bcdb220e24957598afec0639cae60485e1ae25a9c4aff3ba5b7ab3c951"
FRESH16_CALLER_SHA = "90c747cdde528e59ef7167f335990c5b0dd06b40504c2f83568eaa4ca13f7dba"
FRESH16_ENVELOPE_SHA = "e10df2fdf112d6a699406f46c4bb103a3c216ae79de7a59925f1d81d1d8d2a71"
FRESH16_OUTPUT = "/home/runner/work/_temp/d13-query22-reviewed-remaining16-thirteen-one-source03-chain"
REQUIRED10_INPUTS_SHA = "ae7c864b7d377d86d3646f6caada0b241226347a81d51ede6edb3f1613de88c8"
REQUIRED10_CALLER_SHA = "9f89f1032cbafb09b11ecc924199d7a761d8bb2f6caa1289330f6f6db2bd47da"
REQUIRED10_ENVELOPE_SHA = "9fb41b964bf452cf70e21ecaf9c0fd75d2e58ecc9f610fd8e1a6f3b1b11bcec7"
REQUIRED10_OUTPUT = "/home/runner/work/_temp/d13-query22-original36-required10-thirteen-zero-early-source02-chain"
REMAINING27_INPUTS_SHA = '69c4946d6ac5cac855f1248fce2a455902cd12bee3a1b60d3fa12c263bafd428'
REMAINING27_CALLER_SHA = 'aeed2081c2eee685078446f246b2a196592d516167ef771420ac956a645e434f'
REMAINING27_ENVELOPE_SHA = 'caf288a67bbf539a4de434341e8c3c0595570945087e69db6798fd61f2994240'
REMAINING27_OUTPUT = '/home/runner/work/_temp/d13-query22-reviewed-remaining27-generic-fourteen-middle-seam-source02-chain'
OBJECT_LIMIT = 32 * 1024**2
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
BINARY = 'P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection'
ADDED = set([
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0OneOneNineExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenProductCycle",
  "P196.UniformSixRelaxationProbe.FiniteSeventeenSixteenFourteenSparseMonitor",
  "P196.UniformSixRelaxationProbe.FinitePhysicalSeventeenSixteenFourteenSparseMonitor",
  "P196.UniformSixRelaxationProbe.FiniteEncodedSeventeenSixteenFourteenSparseMonitor",
  "P196.UniformSixRelaxationProbe.Query22W12FiniteModel",
  "P196.UniformSixRelaxationProbe.Query22CoupledTwelveRules",
  "P196.UniformSixRelaxationProbe.Query22ThreeColumnFiniteModel",
  "P196.UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules",
  "P196.UniformSixRelaxationProbe.Query22TwoLapFiniteModel",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthRules",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthFiniteModel",
  "P196.UniformSixRelaxationProbe.Query22FifthPatternTenExclusion",
  "P196.UniformSixRelaxationProbe.Query22PeriodicTwelveRules",
  "P196.UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules",
  "P196.UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel",
  "P196.UniformSixRelaxationProbe.Query22FourthDepthNecessity",
  "P196.UniformSixRelaxationProbe.Query22FifthDepthProfile",
  "P196.UniformSixRelaxationProbe.Query22SixthDepthRigidity",
  "P196.UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules",
  "P196.UniformSixRelaxationProbe.Query22TenthCarryCompatibility",
  "P196.UniformSixRelaxationProbe.Query22SeventhEighthProfile",
  "P196.UniformSixRelaxationProbe.Query22LeftCarryOrder",
  "P196.UniformSixRelaxationProbe.Query22LeftSixthRigidity",
  "P196.UniformSixRelaxationProbe.Query22LeftCarryZero",
  "P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity",
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenScalar",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile",
  "P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity",
  "P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary",
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenSeam",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection",
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity",
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapTailProfile",
  "P196.UniformSixRelaxationProbe.Query22TenthObservedTailBoundary",
  "P196.UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary",
  "P196.UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded",
  "P196.UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary",
  "P196.UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors",
  "P196.UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded",
  "P196.UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction",
  "P196.UniformSixRelaxationProbe.Query22C0LaterEleventhScalar",
  "P196.UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile",
  "P196.UniformSixRelaxationProbe.Query22C0HighPairContinuation",
  "P196.UniformSixRelaxationProbe.Query22C0MiddlePairContinuation",
  "P196.UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts",
  "P196.UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift",
  "P196.UniformSixRelaxationProbe.Query22C0LaterBoundaryCore",
  "P196.UniformSixRelaxationProbe.Query22C0ThreeNinthCore",
  "P196.UniformSixRelaxationProbe.Query22C0NineTailRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0LaterTailPropagation",
  "P196.UniformSixRelaxationProbe.Query22C0KOneNinthIntersection",
  "P196.UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0BoundaryFiveInputProfile",
  "P196.UniformSixRelaxationProbe.Query22C0FifteenEleventhRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeNextLayer",
  "P196.UniformSixRelaxationProbe.Query22C0SevenLaterNinthRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0NineTailModeIntersection",
  "P196.UniformSixRelaxationProbe.Query22C0NineTailSurvivorProfile",
  "P196.UniformSixRelaxationProbe.Query22C0CompleteSurvivorNinthProfile",
  "P196.UniformSixRelaxationProbe.Query22C0SurvivorSeamIntersection",
  "P196.UniformSixRelaxationProbe.Query22ObservedEleventhSurvivorProfile",
  "P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection",
  "P196.UniformSixRelaxationProbe.Query22C0TwelveSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve",
  "P196.UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeSeamRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeResidueProfile",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenZeroSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroPhysical",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement",
  "P196.UniformSixRelaxationProbe.Query22ThirdLapPartialProfile",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroBackward",
  "P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection",
  "P196.UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthTail",
  "P196.UniformSixRelaxationProbe.Query22NinthReturnArithmetic",
  "P196.UniformSixRelaxationProbe.Query22C0NinePlateauNextBound",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenBackwardPorts",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge"
])
LATER1 = {"P196.UniformSixRelaxationProbe.Query22C0LaterEleventhScalar"}
ZERO1 = {"P196.UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile"}
C0PREFIX4 = set([
  "P196.UniformSixRelaxationProbe.Query22C0HighPairContinuation",
  "P196.UniformSixRelaxationProbe.Query22C0MiddlePairContinuation",
  "P196.UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts",
  "P196.UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift"
])
C0PREFIX2 = set([
  "P196.UniformSixRelaxationProbe.Query22C0LaterBoundaryCore",
  "P196.UniformSixRelaxationProbe.Query22C0ThreeNinthCore"
])
C0NINE2 = set([
  "P196.UniformSixRelaxationProbe.Query22C0NineTailRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement"
])
C0SEVEN5 = set([
  "P196.UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0BoundaryFiveInputProfile",
  "P196.UniformSixRelaxationProbe.Query22C0FifteenEleventhRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeNextLayer"
])
C0LAST2 = set([
  "P196.UniformSixRelaxationProbe.Query22C0LaterTailPropagation",
  "P196.UniformSixRelaxationProbe.Query22C0KOneNinthIntersection"
])
FIXED_PREFIX2 = set([
  "P196.UniformSixRelaxationProbe.Query22C0SevenLaterNinthRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0NineTailModeIntersection"
])
REMAINING16_PREFIX2 = set([
  "P196.UniformSixRelaxationProbe.Query22C0NineTailSurvivorProfile",
  "P196.UniformSixRelaxationProbe.Query22C0CompleteSurvivorNinthProfile"
])
REMAINING14_PREFIX3 = set([
  "P196.UniformSixRelaxationProbe.Query22C0SurvivorSeamIntersection",
  "P196.UniformSixRelaxationProbe.Query22ObservedEleventhSurvivorProfile",
  "P196.UniformSixRelaxationProbe.Query22C0OneOneSeamProjection"
])
REMAINING11_PREFIX5 = set([
  "P196.UniformSixRelaxationProbe.Query22C0TwelveSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve",
  "P196.UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeSeamRefinement",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeResidueProfile"
])
REMAINING6_ALL6 = set([
  "P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenZeroSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroPhysical",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroNineRefinement",
  "P196.UniformSixRelaxationProbe.Query22ThirdLapPartialProfile",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenZeroBackward"
])
FROZEN49_PREFIX3 = set([
  "P196.UniformSixRelaxationProbe.Query22C0OneOneNineExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix"
])
REMAINING46_PREFIX1 = set(["P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor"])
REMAINING45_PREFIX2 = set(["P196.UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve","P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile"])
REMAINING43_PREFIX1 = set(["P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion"])
REMAINING42_PREFIX2 = set(["P196.UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction","P196.UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve"])
REMAINING40_PREFIX6 = set([
  "P196.UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection",
  "P196.UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts"
])
ADJACENT_MODULES = set([
  "P196.UniformSixRelaxationProbe.NinePairAdjacentBoundary"
])
DUAL_MODULES = set([
  "P196.UniformSixRelaxationProbe.NinePairDualPropagation",
  "P196.UniformSixRelaxationProbe.NinePairDualBoundary"
])
PILOT_NINTH_MODULES = set(["P196.UniformSixRelaxationProbe.Query22C0FourteenNinthTail"])
REMAINING33_PREFIX3 = set(["P196.UniformSixRelaxationProbe.Query22NinthReturnArithmetic","P196.UniformSixRelaxationProbe.Query22C0NinePlateauNextBound","P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix"])
PROFILE_PILOT_MODULES = set(["P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile"])
REMAINING29_PREFIX1 = set(["P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded"])
REMAINING28_PREFIX1 = set(["P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction"])
REMAINING27_PREFIX11 = set(["P196.UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenBackwardPorts","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded","P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge","P196.UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge"])
FRESH16_PREFIX1_MODULES = set(["P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded"])
REQUIRED10_PREFIX1_MODULES = set(["P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly"])
ADDED = ADDED | FRESH16_PREFIX1_MODULES | REQUIRED10_PREFIX1_MODULES
NEW = [
  "P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry"
]
PREFIX5 = set([
  "P196.UniformSixRelaxationProbe.Query22SeventhEighthProfile",
  "P196.UniformSixRelaxationProbe.Query22LeftCarryOrder",
  "P196.UniformSixRelaxationProbe.Query22LeftSixthRigidity",
  "P196.UniformSixRelaxationProbe.Query22LeftCarryZero",
  "P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity"
])
PREFIX2 = set([
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenScalar",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile"
])
PREFIX4 = set([
  "P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity",
  "P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary",
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenSeam",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection"
])

OVERLAP4 = set([
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity",
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapTailProfile",
  "P196.UniformSixRelaxationProbe.Query22TenthObservedTailBoundary",
  "P196.UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement"
])

HOSTED8 = set([
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary",
  "P196.UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded",
  "P196.UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary",
  "P196.UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors",
  "P196.UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded",
  "P196.UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction"
])
LOCAL_MODULES = set([
  "Query22C0HighPairScalar",
  "Query22C0HighPairEleventhScalar"
])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    assert name and '\\' not in name and not p.is_absolute() and '..' not in p.parts
    assert p.as_posix() == name
    return p

def restore(c, repo, out, download, sha):
    watched = {}
    def public(pin):
        path = repo.joinpath(*safe(pin['path']).parts)
        assert c['public_files'][pin['path']] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        assert 0 <= len(data) <= OBJECT_LIMIT
        assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
        watched[path] = (pin['sha256'], pin['bytes'])
        return data
    def put(root, name, data):
        path = root.joinpath(*safe(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        with path.open('xb') as stream:
            stream.write(data)
        path.chmod(0o444)
        return path
    def hardlink(src, root, name):
        path = root.joinpath(*safe(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        os.link(src, path)
        return path
    def pair_tuple(row):
        return (row['source_sha256'], row['object_sha256'], row['imports'])

    context_raw = public(c['accepted_context'])
    base439_raw = public(c['base439_context'])
    assert digest(base439_raw) == BASE439_SHA
    base439 = json.loads(base439_raw)
    assert len(base439['modules']) == 439 and len(base439['files']) == 1058
    base438_raw = public(c['base438_context'])
    assert digest(base438_raw) == BASE438_SHA
    base438 = json.loads(base438_raw)
    assert len(base438['modules']) == 438 and len(base438['files']) == 1056
    base427_raw = public(c['base427_context'])
    assert digest(base427_raw) == BASE427_SHA
    base427 = json.loads(base427_raw)
    assert len(base427['modules']) == 427 and len(base427['files']) == 1034
    base426_raw = public(c['base426_context'])
    assert digest(base426_raw) == BASE426_SHA
    base426 = json.loads(base426_raw)
    assert len(base426['modules']) == 426 and len(base426['files']) == 1032
    base425_raw = public(c['base425_context'])
    assert digest(base425_raw) == BASE425_SHA
    base425 = json.loads(base425_raw)
    assert len(base425['modules']) == 425 and len(base425['files']) == 1030
    base424_raw = public(c['base424_context'])
    assert digest(base424_raw) == BASE424_SHA
    base424 = json.loads(base424_raw)
    assert len(base424['modules']) == 424 and len(base424['files']) == 1028
    base421_raw = public(c['base421_context'])
    assert digest(base421_raw) == BASE421_SHA
    base421 = json.loads(base421_raw)
    assert len(base421['modules']) == 421 and len(base421['files']) == 1022
    base420_raw = public(c['base420_context'])
    assert digest(base420_raw) == BASE420_SHA
    base420 = json.loads(base420_raw)
    assert len(base420['modules']) == 420 and len(base420['files']) == 1020
    base414_raw = public(c['base414_context'])
    assert digest(base414_raw) == BASE414_SHA
    base414 = json.loads(base414_raw)
    assert len(base414['modules']) == 414 and len(base414['files']) == 1008
    base412_raw = public(c['base412_context'])
    assert digest(base412_raw) == BASE412_SHA
    base412 = json.loads(base412_raw)
    assert len(base412['modules']) == 412 and len(base412['files']) == 1004
    base411_raw = public(c['base411_context'])
    assert digest(base411_raw) == BASE411_SHA
    base411 = json.loads(base411_raw)
    assert len(base411['modules']) == 411 and len(base411['files']) == 1002
    base409_raw = public(c['base409_context'])
    assert digest(base409_raw) == BASE409_SHA
    base409 = json.loads(base409_raw)
    assert len(base409['modules']) == 409 and len(base409['files']) == 998
    base408_raw = public(c['base408_context'])
    assert digest(base408_raw) == BASE408_SHA
    base408 = json.loads(base408_raw)
    assert len(base408['modules']) == 408 and len(base408['files']) == 996
    base405_raw = public(c['base405_context'])
    assert digest(base405_raw) == BASE405_SHA
    base405 = json.loads(base405_raw)
    assert len(base405['modules']) == 405 and len(base405['files']) == 990
    base404_raw = public(c['base404_context'])
    assert digest(base404_raw) == BASE404_SHA
    base404 = json.loads(base404_raw)
    assert len(base404['modules']) == 404 and len(base404['files']) == 988
    base398_raw = public(c['base398_context'])
    assert digest(base398_raw) == BASE398_SHA
    base398 = json.loads(base398_raw)
    assert len(base398['modules']) == 398 and len(base398['files']) == 976
    base393_raw = public(c['base393_context'])
    assert digest(base393_raw) == BASE393_SHA
    base393 = json.loads(base393_raw)
    assert len(base393['modules']) == 393 and len(base393['files']) == 966
    base390_raw = public(c['base390_context'])
    assert digest(base390_raw) == BASE390_SHA
    base390 = json.loads(base390_raw)
    assert len(base390['modules']) == 390 and len(base390['files']) == 960
    base388_raw = public(c['base388_context'])
    assert digest(base388_raw) == BASE388_SHA
    base388 = json.loads(base388_raw)
    assert len(base388['modules']) == 388 and len(base388['files']) == 956
    base386_raw = public(c['base386_context'])
    assert digest(base386_raw) == BASE386_SHA
    base386 = json.loads(base386_raw)
    assert len(base386['modules']) == 386 and len(base386['files']) == 952
    base384_raw = public(c['base384_context'])
    assert digest(base384_raw) == BASE384_SHA
    base384 = json.loads(base384_raw)
    assert len(base384['modules']) == 384 and len(base384['files']) == 948
    base382_raw = public(c['base382_context'])
    assert digest(base382_raw) == BASE382_SHA
    base382 = json.loads(base382_raw)
    assert len(base382['modules']) == 382 and len(base382['files']) == 944
    base377_raw = public(c['base377_context'])
    assert digest(base377_raw) == BASE377_SHA
    base377 = json.loads(base377_raw)
    assert len(base377['modules']) == 377 and len(base377['files']) == 934
    base375_raw = public(c['base375_context'])
    assert digest(base375_raw) == BASE375_SHA
    base375 = json.loads(base375_raw)
    assert len(base375['modules']) == 375 and len(base375['files']) == 930
    base373_raw = public(c['base373_context'])
    assert digest(base373_raw) == BASE373_SHA
    base373 = json.loads(base373_raw)
    assert len(base373['modules']) == 373 and len(base373['files']) == 926
    base369_raw = public(c['base369_context'])
    assert digest(base369_raw) == BASE369_SHA
    base369 = json.loads(base369_raw)
    assert len(base369['modules']) == 369 and len(base369['files']) == 918
    base368_raw = public(c['base368_context'])
    assert digest(base368_raw) == BASE368_SHA
    base368 = json.loads(base368_raw)
    assert len(base368['modules']) == 368 and len(base368['files']) == 916
    base367_raw = public(c['base367_context'])
    assert digest(base367_raw) == BASE367_SHA
    base367 = json.loads(base367_raw)
    assert len(base367['modules']) == 367 and len(base367['files']) == 914
    base365_raw = public(c['base365_context'])
    base357_raw = public(c['base357_context'])
    local_entries_raw = public(c['local_original_entries'])
    assert digest(base365_raw) == BASE365_SHA and digest(base357_raw) == BASE357_SHA
    assert digest(local_entries_raw) == LOCAL_ENTRIES_SHA
    base365, base357, local_entries = json.loads(base365_raw), json.loads(base357_raw), json.loads(local_entries_raw)
    assert len(base365['modules']) == 365 and len(base365['files']) == 910
    assert len(base357['modules']) == 357 and len(base357['files']) == 894
    assert set(local_entries['modules']) == LOCAL_MODULES and len(local_entries['files']) == 4
    base353_raw = public(c['base353_context'])
    assert digest(base353_raw) == BASE353_SHA
    base353 = json.loads(base353_raw)
    assert len(base353['modules']) == 353 and len(base353['files']) == 886
    base349_raw = public(c['base349_context'])
    assert digest(base349_raw) == BASE349_SHA
    base349 = json.loads(base349_raw)
    assert len(base349['modules']) == 349 and len(base349['files']) == 878
    base347_raw = public(c['base347_context'])
    assert digest(base347_raw) == BASE347_SHA
    base347 = json.loads(base347_raw)
    assert len(base347['modules']) == 347 and len(base347['files']) == 874
    base342_raw = public(c['base342_context'])
    assert digest(base342_raw) == BASE342_SHA
    base342 = json.loads(base342_raw)
    assert len(base342['modules']) == 342 and len(base342['files']) == 864
    base337_raw = public(c['base337_context'])
    profile334_raw = public(c['profile334_context'])
    base339_raw = public(c['base339_context'])
    assert digest(base337_raw) == BASE337_SHA
    assert digest(profile334_raw) == PROFILE334_SHA
    assert digest(base339_raw) == BASE339_SHA
    base337, profile334, base339 = json.loads(base337_raw), json.loads(profile334_raw), json.loads(base339_raw)
    assert len(base337['modules']) == 337 and len(base337['files']) == 854
    assert len(profile334['modules']) == 334 and len(profile334['files']) == 848
    assert len(base339['modules']) == 339 and len(base339['files']) == 858
    base335_raw = public(c['base335_context'])
    assert digest(base335_raw) == BASE335_SHA
    base335 = json.loads(base335_raw)
    assert len(base335['modules']) == 335 and len(base335['files']) == 850
    base334_raw = public(c['base334_context'])
    assert digest(base334_raw) == BASE334_SHA
    base334 = json.loads(base334_raw)
    assert len(base334['modules']) == 334 and len(base334['files']) == 848
    base333_raw = public(c['base333_context'])
    assert digest(base333_raw) == BASE333_SHA
    base333 = json.loads(base333_raw)
    assert len(base333['modules']) == 333 and len(base333['files']) == 846
    base331_raw = public(c['base331_context'])
    assert digest(base331_raw) == BASE331_SHA
    base331 = json.loads(base331_raw)
    assert len(base331['modules']) == 331 and len(base331['files']) == 842
    base330_raw = public(c['base330_context'])
    assert digest(base330_raw) == BASE330_SHA
    base322_raw = public(c['base322_context'])
    base328_raw = public(c['base328_context'])
    assert digest(base328_raw) == BASE328_SHA
    base326_raw = public(c['base326_context'])
    assert digest(base326_raw) == BASE326_SHA
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base322_raw) == BASE322_SHA
    ctx, base322, base326, base328, base330 = json.loads(context_raw), json.loads(base322_raw), json.loads(base326_raw), json.loads(base328_raw), json.loads(base330_raw)
    assert len(base330['modules']) == 330 and len(base330['files']) == 840
    assert len(base328['modules']) == 328 and len(base328['files']) == 836
    assert len(base326['modules']) == 326 and len(base326['files']) == 832
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 440
    assert len(ctx['files']) == 1060
    assert len(base322['modules']) == 322 and len(base322['files']) == 824
    assert set(base365['modules']) == set(base322['modules']) | (ADDED - LATER1 - ZERO1 - C0PREFIX4 - C0PREFIX2 - C0NINE2 - C0SEVEN5 - C0LAST2 - FIXED_PREFIX2 - REMAINING16_PREFIX2 - REMAINING14_PREFIX3 - REMAINING11_PREFIX5 - REMAINING6_ALL6 - FROZEN49_PREFIX3 - REMAINING46_PREFIX1 - REMAINING45_PREFIX2 - REMAINING43_PREFIX1 - REMAINING42_PREFIX2 - REMAINING40_PREFIX6 - PILOT_NINTH_MODULES - REMAINING33_PREFIX3 - PROFILE_PILOT_MODULES - REMAINING29_PREFIX1 - REMAINING28_PREFIX1 - REMAINING27_PREFIX11 - FRESH16_PREFIX1_MODULES - REQUIRED10_PREFIX1_MODULES)
    assert set(base367['modules']) == set(base365['modules']) | LOCAL_MODULES
    assert not LATER1 & set(base367['modules'])
    assert set(base368['modules']) == set(base367['modules']) | LATER1
    assert not ZERO1 & set(base368['modules'])
    assert set(base369['modules']) == set(base368['modules']) | ZERO1
    assert not C0PREFIX4 & set(base369['modules'])
    assert set(base373['modules']) == set(base369['modules']) | C0PREFIX4
    assert not C0PREFIX2 & set(base373['modules'])
    assert set(base375['modules']) == set(base373['modules']) | C0PREFIX2
    assert not C0NINE2 & set(base375['modules'])
    assert set(base377['modules']) == set(base375['modules']) | C0NINE2
    assert not C0SEVEN5 & set(base377['modules'])
    assert set(base382['modules']) == set(base377['modules']) | C0SEVEN5
    assert not C0LAST2 & set(base382['modules'])
    assert set(base384['modules']) == set(base382['modules']) | C0LAST2
    assert not DUAL_MODULES & set(base384['modules'])
    assert set(base386['modules']) == set(base384['modules']) | DUAL_MODULES
    assert not FIXED_PREFIX2 & set(base386['modules'])
    assert set(base388['modules']) == set(base386['modules']) | FIXED_PREFIX2
    assert not REMAINING16_PREFIX2 & set(base388['modules'])
    assert set(base390['modules']) == set(base388['modules']) | REMAINING16_PREFIX2
    assert not REMAINING14_PREFIX3 & set(base390['modules'])
    assert set(base393['modules']) == set(base390['modules']) | REMAINING14_PREFIX3
    assert not REMAINING11_PREFIX5 & set(base393['modules'])
    assert set(base398['modules']) == set(base393['modules']) | REMAINING11_PREFIX5
    assert not REMAINING6_ALL6 & set(base398['modules'])
    assert set(base404['modules']) == set(base398['modules']) | REMAINING6_ALL6
    assert not ADJACENT_MODULES & set(base404['modules'])
    assert set(base405['modules']) == set(base404['modules']) | ADJACENT_MODULES
    assert not FROZEN49_PREFIX3 & set(base405['modules'])
    assert set(base408['modules']) == set(base405['modules']) | FROZEN49_PREFIX3
    assert not REMAINING46_PREFIX1 & set(base408['modules'])
    assert set(base409['modules']) == set(base408['modules']) | REMAINING46_PREFIX1
    assert not REMAINING45_PREFIX2 & set(base409['modules'])
    assert set(base411['modules']) == set(base409['modules']) | REMAINING45_PREFIX2
    assert not REMAINING43_PREFIX1 & set(base411['modules'])
    assert set(base412['modules']) == set(base411['modules']) | REMAINING43_PREFIX1
    assert not REMAINING42_PREFIX2 & set(base412['modules'])
    assert set(base414['modules']) == set(base412['modules']) | REMAINING42_PREFIX2
    assert not REMAINING40_PREFIX6 & set(base414['modules'])
    assert set(base420['modules']) == set(base414['modules']) | REMAINING40_PREFIX6
    assert not PILOT_NINTH_MODULES & set(base420['modules'])
    assert set(base421['modules']) == set(base420['modules']) | PILOT_NINTH_MODULES
    assert not REMAINING33_PREFIX3 & set(base421['modules'])
    assert set(base424['modules']) == set(base421['modules']) | REMAINING33_PREFIX3
    assert not PROFILE_PILOT_MODULES & set(base424['modules'])
    assert set(base425['modules']) == set(base424['modules']) | PROFILE_PILOT_MODULES
    assert not REMAINING29_PREFIX1 & set(base425['modules'])
    assert set(base426['modules']) == set(base425['modules']) | REMAINING29_PREFIX1
    assert not REMAINING28_PREFIX1 & set(base426['modules'])
    assert set(base427['modules']) == set(base426['modules']) | REMAINING28_PREFIX1
    assert not REMAINING27_PREFIX11 & set(base427['modules'])
    assert set(base438['modules']) == set(base427['modules']) | REMAINING27_PREFIX11
    assert not FRESH16_PREFIX1_MODULES & set(base438['modules'])
    assert set(base439['modules']) == set(base438['modules']) | FRESH16_PREFIX1_MODULES
    assert not REQUIRED10_PREFIX1_MODULES & set(base439['modules'])
    assert set(ctx['modules']) == set(base439['modules']) | REQUIRED10_PREFIX1_MODULES
    assert set(base342['modules']) == set(base339['modules']) | set(profile334['modules'])
    assert not PREFIX5 & set(base342['modules'])
    assert set(base347['modules']) == set(base342['modules']) | PREFIX5
    assert not PREFIX2 & set(base347['modules'])
    assert set(base349['modules']) == set(base347['modules']) | PREFIX2
    assert not PREFIX4 & set(base349['modules'])
    assert set(base353['modules']) == set(base349['modules']) | PREFIX4
    assert not OVERLAP4 & set(base353['modules'])
    assert set(base357['modules']) == set(base353['modules']) | OVERLAP4
    assert not HOSTED8 & set(base357['modules'])
    assert set(base365['modules']) == set(base357['modules']) | HOSTED8
    assert not LOCAL_MODULES & set(base365['modules'])
    assert not set(local_entries['files']) & set(base365['files'])
    for module in LOCAL_MODULES:
        assert ctx['modules'][module] == local_entries['modules'][module]
    for name, pin in local_entries['files'].items():
        assert ctx['files'][name] == pin
    for prior in (base322, base326, base328, base330, base331, base333, base334, base335, base337, profile334, base339, base342, base347, base349, base353, base357, base365, base367, base368, base369, base373, base375, base377, base382, base384, base386, base388, base390, base393, base398, base404, base405, base408, base409, base411, base412, base414, base420, base421, base424, base425, base426, base427, base438, base439):
        for module, row in prior['modules'].items():
            assert ctx['modules'][module] == row
        for name, pin in prior['files'].items():
            assert ctx['files'][name] == pin
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    expected_accepted = dict(base322['files'])
    for module in ADDED | LOCAL_MODULES | DUAL_MODULES | ADJACENT_MODULES:
        row = ctx['modules'][module]
        assert row['new_compilation'] is False
        for kind in ('source', 'object'):
            assert row[kind] not in expected_accepted
            pin = ctx['files'][row[kind]]
            assert pin['sha256'] == row[kind + '_sha256']
            assert pin.get('bytes') in (None, row[kind + '_bytes'])
            expected_accepted[row[kind]] = pin
    assert expected_accepted == ctx['files']

    # The322 delegate stages exactly the four originally accepted joint sources.
    # Copy four originals and109 further hosted pairs, then2 local,2 selected Dual and1 selected Adjacent pair; stage9 new sources.
    assert c['target_order'] == NEW and set(c['targets']) == set(NEW)
    assert not set(NEW) & set(ctx['modules'])
    assert len(c['accepted_after322_groups']) == 43
    assert {m for g in c['accepted_after322_groups'] for m in g['modules']} == ADDED
    old_plan = json.loads(public(c['base322_plan']))
    assert old_plan['accepted_context'] == c['base322_context']
    assert old_plan['restoration_helper'] == c['base322_restoration_helper']
    assert old_plan['verified_dependency_count'] == 322
    assert old_plan['modules'] == base322['modules']
    assert old_plan['target_order'] == c['historical_joint4_source_order']
    assert old_plan['targets'] == c['historical_joint4_source_targets']
    assert set(old_plan['target_order']) <= ADDED and len(old_plan['target_order']) == 4
    expected_old_files = dict(base322['files'])
    for module in old_plan['target_order']:
        prior = old_plan['targets'][module]
        row = ctx['modules'][module]
        assert prior['source'] == row['source'] and prior['object'] == row['object']
        assert prior['source_sha256'] == row['source_sha256']
        assert prior['source_bytes'] == row['source_bytes'] and prior['imports'] == row['imports']
        assert prior['source'] not in expected_old_files
        expected_old_files[prior['source']] = {'sha256': prior['source_sha256'], 'bytes': prior['source_bytes']}
    assert old_plan['files'] == expected_old_files and len(expected_old_files) == 828
    old_helper_raw = public(c['base322_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base322_restoration_helper']['path']),
                              run_name='accepted322_original_joint4_source_restore')
    payload, archive_path, recovery322, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery322['status'] == 'EXACT_322_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery322['base319_recovery']['base297_recovery']['base288_recovery']['base287_recovery']['base281_recovery']['base275_recovery']['base270_recovery']['base250_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered6_groups = [g for g in c['accepted_after322_groups']
                         if g['original_output'] == RECOVERED6_OUTPUT]
    assert len(recovered6_groups) == 1
    assert set(recovered6_groups[0]['modules']) == REMAINING6_ALL6
    assert recovered6_groups[0]['original_receipt_commit'] == '555cfb010bfc582ca10b9608c75ee35d01a059d5'
    original_inputs_raw = public(c['recovered6_inputs_api'])
    assert digest(original_inputs_raw) == RECOVERED6_INPUTS_SHA
    original_inputs_api = runpy.run_path(str(repo / c['recovered6_inputs_api']['path']),
                                         run_name='exact_original_remaining6_inputs_only')
    frozen49_groups = [g for g in c['accepted_after322_groups']
                       if g['original_output'] == FROZEN49_OUTPUT]
    assert len(frozen49_groups) == 1
    assert set(frozen49_groups[0]['modules']) == FROZEN49_PREFIX3
    assert frozen49_groups[0]['original_receipt_commit'] == '0af22ac44d22c44f9cf06c8e1a3b3d88bb59acdb'
    assert frozen49_groups[0]['original_caller_envelope'] == c['original49_caller_envelope']
    assert frozen49_groups[0]['original_publication_helper'] == c['original49_inputs_api']
    frozen49_inputs_raw = public(c['original49_inputs_api'])
    assert digest(frozen49_inputs_raw) == FROZEN49_INPUTS_SHA
    frozen49_envelope_raw = public(c['original49_caller_envelope'])
    assert digest(frozen49_envelope_raw) == FROZEN49_ENVELOPE_SHA
    frozen49_inputs_api = runpy.run_path(str(repo / c['original49_inputs_api']['path']),
                                        run_name='exact_original_frozen49_inputs_only')
    remaining46_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == REMAINING46_OUTPUT]
    assert len(remaining46_groups) == 1
    assert set(remaining46_groups[0]['modules']) == REMAINING46_PREFIX1
    assert remaining46_groups[0]['original_receipt_commit'] == 'cba83f2146f913f2c97c400b7511d7d7c0694ac1'
    assert remaining46_groups[0]['original_caller_envelope'] == c['original46_caller_envelope']
    assert remaining46_groups[0]['original_publication_helper'] == c['original46_inputs_api']
    remaining46_inputs_raw = public(c['original46_inputs_api'])
    assert digest(remaining46_inputs_raw) == REMAINING46_INPUTS_SHA
    remaining46_envelope_raw = public(c['original46_caller_envelope'])
    assert digest(remaining46_envelope_raw) == REMAINING46_ENVELOPE_SHA
    remaining46_inputs_api = runpy.run_path(str(repo / c['original46_inputs_api']['path']),
                                           run_name='exact_original_remaining46_inputs_only')
    remaining45_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == REMAINING45_OUTPUT]
    assert len(remaining45_groups) == 1
    assert set(remaining45_groups[0]['modules']) == REMAINING45_PREFIX2
    assert remaining45_groups[0]['original_receipt_commit'] == 'cb91c88960ffef1f7037a95b4ff1b35dece23918'
    assert remaining45_groups[0]['original_caller_envelope'] == c['original45_caller_envelope']
    assert remaining45_groups[0]['original_publication_helper'] == c['original45_inputs_api']
    assert remaining45_groups[0]['publication_recovery_helper'] == c['original45_count_api']
    assert remaining45_groups[0]['original_native_publication']['status'] == 'failed'
    assert remaining45_groups[0]['original_native_publication']['exit_code'] == 1
    assert remaining45_groups[0]['original_native_publication']['hosted_manifest'] is None
    remaining45_inputs_raw = public(c['original45_inputs_api'])
    assert digest(remaining45_inputs_raw) == REMAINING45_INPUTS_SHA
    remaining45_count_raw = public(c['original45_count_api'])
    assert digest(remaining45_count_raw) == REMAINING45_COUNT_API_SHA
    remaining45_envelope_raw = public(c['original45_caller_envelope'])
    assert digest(remaining45_envelope_raw) == REMAINING45_ENVELOPE_SHA
    remaining45_inputs_api = runpy.run_path(str(repo / c['original45_inputs_api']['path']),
                                           run_name='exact_original_remaining45_envelope_only')
    remaining45_count_api = runpy.run_path(str(repo / c['original45_count_api']['path']),
                                          run_name='exact_original_remaining45_count81_inputs')
    remaining43_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == REMAINING43_OUTPUT]
    assert len(remaining43_groups) == 1
    assert set(remaining43_groups[0]['modules']) == REMAINING43_PREFIX1
    assert remaining43_groups[0]['original_receipt_commit'] == 'eb3aac8fcee8d654ec20d46f782fab50a5b33641'
    assert remaining43_groups[0]['original_caller_envelope'] == c['original43_caller_envelope']
    assert remaining43_groups[0]['original_publication_helper'] == c['original43_inputs_api']
    assert remaining43_groups[0]['original_publication_exit_code'] == 0
    remaining43_inputs_raw = public(c['original43_inputs_api'])
    assert digest(remaining43_inputs_raw) == REMAINING43_INPUTS_SHA
    remaining43_envelope_raw = public(c['original43_caller_envelope'])
    assert digest(remaining43_envelope_raw) == REMAINING43_ENVELOPE_SHA
    remaining43_inputs_api = runpy.run_path(str(repo / c['original43_inputs_api']['path']),
                                           run_name='exact_original_remaining43_inputs_only')
    remaining42_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == REMAINING42_OUTPUT]
    assert len(remaining42_groups) == 1
    assert set(remaining42_groups[0]['modules']) == REMAINING42_PREFIX2
    assert remaining42_groups[0]['original_receipt_commit'] == '85832fc019c9d6e288ffc728193531850ebf9b08'
    assert remaining42_groups[0]['original_caller_envelope'] == c['original42_caller_envelope']
    assert remaining42_groups[0]['original_publication_helper'] == c['original42_inputs_api']
    assert remaining42_groups[0]['original_publication_exit_code'] == 0
    remaining42_inputs_raw = public(c['original42_inputs_api'])
    assert digest(remaining42_inputs_raw) == REMAINING42_INPUTS_SHA
    remaining42_envelope_raw = public(c['original42_caller_envelope'])
    assert digest(remaining42_envelope_raw) == REMAINING42_ENVELOPE_SHA
    remaining42_inputs_api = runpy.run_path(str(repo / c['original42_inputs_api']['path']),
                                           run_name='exact_original_remaining42_inputs_only')
    remaining40_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == REMAINING40_OUTPUT]
    assert len(remaining40_groups) == 1
    assert set(remaining40_groups[0]['modules']) == REMAINING40_PREFIX6
    assert remaining40_groups[0]['original_receipt_commit'] == '977bc65d8663663dac1aebfd61f78f00db9cc7ad'
    assert remaining40_groups[0]['original_caller_envelope'] == c['original40_caller_envelope']
    assert remaining40_groups[0]['original_publication_helper'] == c['original40_inputs_api']
    assert remaining40_groups[0]['original_publication_exit_code'] == 0
    remaining40_inputs_raw = public(c['original40_inputs_api'])
    assert digest(remaining40_inputs_raw) == REMAINING40_INPUTS_SHA
    remaining40_envelope_raw = public(c['original40_caller_envelope'])
    assert digest(remaining40_envelope_raw) == REMAINING40_ENVELOPE_SHA
    remaining40_inputs_api = runpy.run_path(str(repo / c['original40_inputs_api']['path']),
                                           run_name='exact_original_remaining40_inputs_only')
    pilot_ninth_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == PILOT_NINTH_OUTPUT]
    assert len(pilot_ninth_groups) == 1
    assert set(pilot_ninth_groups[0]['modules']) == PILOT_NINTH_MODULES
    assert pilot_ninth_groups[0]['original_receipt_commit'] == 'd3fff25a4aa32d6161d8a324ed1ecd081db0f1b3'
    assert pilot_ninth_groups[0]['original_dependency_count'] == 420
    assert pilot_ninth_groups[0]['original_master_status'] == 'passed'
    assert pilot_ninth_groups[0]['original_caller_envelope'] == c['original_pilot_ninth_caller_envelope']
    assert pilot_ninth_groups[0]['original_publication_helper'] == c['original_pilot_ninth_inputs_api']
    assert pilot_ninth_groups[0]['original_publication_exit_code'] == 0
    pilot_ninth_inputs_raw = public(c['original_pilot_ninth_inputs_api'])
    assert digest(pilot_ninth_inputs_raw) == PILOT_NINTH_INPUTS_SHA
    pilot_ninth_envelope_raw = public(c['original_pilot_ninth_caller_envelope'])
    assert digest(pilot_ninth_envelope_raw) == PILOT_NINTH_ENVELOPE_SHA
    pilot_ninth_inputs_api = runpy.run_path(str(repo / c['original_pilot_ninth_inputs_api']['path']),
                                           run_name='exact_original_ninth_pilot_inputs_only')
    remaining33_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == REMAINING33_OUTPUT]
    assert len(remaining33_groups) == 1
    assert set(remaining33_groups[0]['modules']) == REMAINING33_PREFIX3
    assert remaining33_groups[0]['original_receipt_commit'] == 'd78a910ba1dba5da5115fc86a2d0a8c65876f0bf'
    assert remaining33_groups[0]['original_dependency_count'] == 421
    assert remaining33_groups[0]['original_master_status'] == 'failed'
    assert remaining33_groups[0]['original_caller_envelope'] == c['original33_caller_envelope']
    assert remaining33_groups[0]['original_publication_helper'] == c['original33_inputs_api']
    assert remaining33_groups[0]['original_publication_exit_code'] == 0
    remaining33_inputs_raw = public(c['original33_inputs_api'])
    assert digest(remaining33_inputs_raw) == REMAINING33_INPUTS_SHA
    remaining33_envelope_raw = public(c['original33_caller_envelope'])
    assert digest(remaining33_envelope_raw) == REMAINING33_ENVELOPE_SHA
    remaining33_inputs_api = runpy.run_path(str(repo / c['original33_inputs_api']['path']),
                                           run_name='exact_original_remaining33_inputs_only')
    profile_pilot_groups = [g for g in c['accepted_after322_groups']
                           if g['original_output'] == PROFILE_PILOT_OUTPUT]
    assert len(profile_pilot_groups) == 1
    assert set(profile_pilot_groups[0]['modules']) == PROFILE_PILOT_MODULES
    assert profile_pilot_groups[0]['original_receipt_commit'] == 'dfdb414ceea7eceec75374e02f24087c41ade4f9'
    assert profile_pilot_groups[0]['original_dependency_count'] == 424
    assert profile_pilot_groups[0]['original_master_status'] == 'passed'
    assert profile_pilot_groups[0]['original_caller_envelope'] == c['original_profile_pilot_caller_envelope']
    assert profile_pilot_groups[0]['original_publication_helper'] == c['original_profile_pilot_inputs_api']
    assert profile_pilot_groups[0]['original_publication_exit_code'] == 0
    profile_pilot_inputs_raw = public(c['original_profile_pilot_inputs_api'])
    assert digest(profile_pilot_inputs_raw) == PROFILE_PILOT_INPUTS_SHA
    profile_pilot_envelope_raw = public(c['original_profile_pilot_caller_envelope'])
    assert digest(profile_pilot_envelope_raw) == PROFILE_PILOT_ENVELOPE_SHA
    profile_pilot_inputs_api = runpy.run_path(str(repo / c['original_profile_pilot_inputs_api']['path']),
                                             run_name='exact_original_profile_pilot_inputs_only')
    remaining29_groups = [g for g in c['accepted_after322_groups']
                           if g['original_output'] == REMAINING29_OUTPUT]
    assert len(remaining29_groups) == 1
    assert set(remaining29_groups[0]['modules']) == REMAINING29_PREFIX1
    assert remaining29_groups[0]['original_receipt_commit'] == '3df36e854f615e869a423bbf52ebbc0a069219ef'
    assert remaining29_groups[0]['original_dependency_count'] == 425
    assert remaining29_groups[0]['original_master_status'] == 'failed'
    assert remaining29_groups[0]['original_caller_envelope'] == c['original_remaining29_caller_envelope']
    assert remaining29_groups[0]['original_publication_helper'] == c['original_remaining29_inputs_api']
    assert remaining29_groups[0]['original_publication_exit_code'] == 0
    remaining29_inputs_raw = public(c['original_remaining29_inputs_api'])
    assert digest(remaining29_inputs_raw) == REMAINING29_INPUTS_SHA
    remaining29_envelope_raw = public(c['original_remaining29_caller_envelope'])
    assert digest(remaining29_envelope_raw) == REMAINING29_ENVELOPE_SHA
    remaining29_inputs_api = runpy.run_path(str(repo / c['original_remaining29_inputs_api']['path']),
                                             run_name='exact_original_remaining29_inputs_only')
    remaining28_groups = [g for g in c['accepted_after322_groups']
                           if g['original_output'] == REMAINING28_OUTPUT]
    assert len(remaining28_groups) == 1
    assert set(remaining28_groups[0]['modules']) == REMAINING28_PREFIX1
    assert remaining28_groups[0]['original_receipt_commit'] == 'f132abd94351b8f741d33e2da6a12af803a7784f'
    assert remaining28_groups[0]['original_dependency_count'] == 426
    assert remaining28_groups[0]['original_master_status'] == 'failed'
    assert remaining28_groups[0]['original_caller_envelope'] == c['original_remaining28_caller_envelope']
    assert remaining28_groups[0]['original_publication_helper'] == c['original_remaining28_inputs_api']
    assert remaining28_groups[0]['original_publication_exit_code'] == 0
    remaining28_inputs_raw = public(c['original_remaining28_inputs_api'])
    assert digest(remaining28_inputs_raw) == REMAINING28_INPUTS_SHA
    remaining28_envelope_raw = public(c['original_remaining28_caller_envelope'])
    assert digest(remaining28_envelope_raw) == REMAINING28_ENVELOPE_SHA
    remaining28_inputs_api = runpy.run_path(str(repo / c['original_remaining28_inputs_api']['path']),
                                             run_name='exact_original_remaining28_inputs_only')
    remaining27_groups = [g for g in c['accepted_after322_groups']
                           if g['original_output'] == REMAINING27_OUTPUT]
    assert len(remaining27_groups) == 1
    assert set(remaining27_groups[0]['modules']) == REMAINING27_PREFIX11
    assert remaining27_groups[0]['original_receipt_commit'] == '20642b0dde3b3d90b5704ec5759492fd39f39977'
    assert remaining27_groups[0]['original_dependency_count'] == 427
    assert remaining27_groups[0]['original_master_status'] == 'failed'
    assert remaining27_groups[0]['original_caller_envelope'] == c['original_remaining27_caller_envelope']
    assert remaining27_groups[0]['original_publication_helper'] == c['original_remaining27_inputs_api']
    assert remaining27_groups[0]['original_publication_exit_code'] == 0
    remaining27_inputs_raw = public(c['original_remaining27_inputs_api'])
    assert digest(remaining27_inputs_raw) == REMAINING27_INPUTS_SHA
    remaining27_envelope_raw = public(c['original_remaining27_caller_envelope'])
    assert digest(remaining27_envelope_raw) == REMAINING27_ENVELOPE_SHA
    remaining27_inputs_api = runpy.run_path(str(repo / c['original_remaining27_inputs_api']['path']),
                                             run_name='exact_original_remaining27_inputs_only')
    fresh16_groups = [g for g in c['accepted_after322_groups']
                       if g['original_output'] == FRESH16_OUTPUT]
    assert len(fresh16_groups) == 1
    fresh16_group = fresh16_groups[0]
    assert set(fresh16_group['modules']) == FRESH16_PREFIX1_MODULES
    assert fresh16_group['original_source_commit'] == "4901894fcf05d25a63251d00b1935ae448ae1baa"
    assert fresh16_group['original_receipt_commit'] == "43492edbd8c0c6fa98d1ec2c2b4b503e77deb6e3"
    assert fresh16_group['original_dependency_count'] == 438
    assert fresh16_group['original_master_status'] == 'failed'
    assert fresh16_group['original_target_order'] == ["P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded","P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly","P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts","P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn","P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau","P196.UniformSixRelaxationProbe.Query22C0ThirteenExcluded","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry","P196.UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts","P196.UniformSixRelaxationProbe.Query22C0FourteenNinthReturn","P196.UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward"]
    assert fresh16_group['original_completed_targets'] == ["P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded"]
    assert fresh16_group['failed_target'] == "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly"
    assert fresh16_group['original_caller_envelope'] == c['original_fresh16_caller_envelope']
    assert fresh16_group['original_publication_helper'] == c['original_fresh16_inputs_api']
    assert fresh16_group['original_publication_exit_code'] == 0
    assert fresh16_group['original_object_acquisitions_closed'] is True
    fresh16_inputs_raw = public(c['original_fresh16_inputs_api'])
    assert digest(fresh16_inputs_raw) == FRESH16_INPUTS_SHA
    fresh16_envelope_raw = public(c['original_fresh16_caller_envelope'])
    assert digest(fresh16_envelope_raw) == FRESH16_ENVELOPE_SHA
    fresh16_inputs_api = runpy.run_path(str(repo / c['original_fresh16_inputs_api']['path']),
                                       run_name='exact_original_fresh16_inputs_only')
    required10_groups = [g for g in c['accepted_after322_groups']
                          if g['original_output'] == REQUIRED10_OUTPUT]
    assert len(required10_groups) == 1
    required10_group = required10_groups[0]
    assert set(required10_group['modules']) == REQUIRED10_PREFIX1_MODULES
    assert required10_group['original_source_commit'] == "297bbaf91ebad71732656b584f4e460a123e91d3"
    assert required10_group['original_receipt_commit'] == "d9bde28bf13fee31a46474a56b7653a238136cf5"
    assert required10_group['original_dependency_count'] == 439
    assert required10_group['original_master_status'] == 'failed'
    assert required10_group['original_target_order'] == ["P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly","P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts","P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn","P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau","P196.UniformSixRelaxationProbe.Query22C0ThirteenExcluded","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry","P196.UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry"]
    assert required10_group['original_completed_targets'] == ["P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly"]
    assert required10_group['failed_target'] == "P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts"
    assert required10_group['original_caller_envelope'] == c['original_required10_caller_envelope']
    assert required10_group['original_publication_helper'] == c['original_required10_inputs_api']
    assert required10_group['original_publication_exit_code'] == 0
    assert required10_group['original_object_acquisitions_closed'] is True
    required10_inputs_raw = public(c['original_required10_inputs_api'])
    assert digest(required10_inputs_raw) == REQUIRED10_INPUTS_SHA
    required10_envelope_raw = public(c['original_required10_caller_envelope'])
    assert digest(required10_envelope_raw) == REQUIRED10_ENVELOPE_SHA
    required10_inputs_api = runpy.run_path(str(repo / c['original_required10_inputs_api']['path']),
                                         run_name='exact_original_required10_inputs_only')
    ordinary_inputs = publisher['Inputs']
    def inputs_for_original_group(root):
        if root == Path(RECOVERED6_OUTPUT):
            return original_inputs_api['Inputs'](root)
        if root == Path(FROZEN49_OUTPUT):
            bound_inputs = frozen49_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=FROZEN49_ENVELOPE_SHA,
                                            pins_sha256=FROZEN49_CALLER_SHA, recovered=[])
            envelope = frozen49_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(frozen49_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', FROZEN49_CALLER_SHA)
            frozen49_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING46_OUTPUT):
            bound_inputs = remaining46_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING46_ENVELOPE_SHA,
                                            pins_sha256=REMAINING46_CALLER_SHA, recovered=[])
            envelope = remaining46_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining46_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING46_CALLER_SHA)
            remaining46_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING45_OUTPUT):
            bound_inputs = remaining45_count_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING45_ENVELOPE_SHA,
                                            pins_sha256=REMAINING45_CALLER_SHA, recovered=[])
            envelope = remaining45_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining45_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING45_CALLER_SHA)
            remaining45_count_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING43_OUTPUT):
            bound_inputs = remaining43_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING43_ENVELOPE_SHA,
                                            pins_sha256=REMAINING43_CALLER_SHA, recovered=[])
            envelope = remaining43_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining43_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING43_CALLER_SHA)
            remaining43_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING42_OUTPUT):
            bound_inputs = remaining42_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING42_ENVELOPE_SHA,
                                            pins_sha256=REMAINING42_CALLER_SHA, recovered=[])
            envelope = remaining42_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining42_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING42_CALLER_SHA)
            remaining42_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING40_OUTPUT):
            bound_inputs = remaining40_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING40_ENVELOPE_SHA,
                                            pins_sha256=REMAINING40_CALLER_SHA, recovered=[])
            envelope = remaining40_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining40_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING40_CALLER_SHA)
            remaining40_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(PILOT_NINTH_OUTPUT):
            bound_inputs = pilot_ninth_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=PILOT_NINTH_ENVELOPE_SHA,
                                            pins_sha256=PILOT_NINTH_CALLER_SHA, recovered=[])
            envelope = pilot_ninth_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(pilot_ninth_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', PILOT_NINTH_CALLER_SHA)
            pilot_ninth_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING33_OUTPUT):
            bound_inputs = remaining33_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING33_ENVELOPE_SHA,
                                            pins_sha256=REMAINING33_CALLER_SHA, recovered=[])
            envelope = remaining33_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining33_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING33_CALLER_SHA)
            remaining33_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(PROFILE_PILOT_OUTPUT):
            bound_inputs = profile_pilot_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=PROFILE_PILOT_ENVELOPE_SHA,
                                            pins_sha256=PROFILE_PILOT_CALLER_SHA, recovered=[])
            envelope = profile_pilot_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(profile_pilot_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', PROFILE_PILOT_CALLER_SHA)
            profile_pilot_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING29_OUTPUT):
            bound_inputs = remaining29_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING29_ENVELOPE_SHA,
                                            pins_sha256=REMAINING29_CALLER_SHA, recovered=[])
            envelope = remaining29_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining29_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING29_CALLER_SHA)
            remaining29_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING28_OUTPUT):
            bound_inputs = remaining28_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING28_ENVELOPE_SHA,
                                            pins_sha256=REMAINING28_CALLER_SHA, recovered=[])
            envelope = remaining28_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining28_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING28_CALLER_SHA)
            remaining28_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REMAINING27_OUTPUT):
            bound_inputs = remaining27_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REMAINING27_ENVELOPE_SHA,
                                            pins_sha256=REMAINING27_CALLER_SHA, recovered=[])
            envelope = remaining27_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(remaining27_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REMAINING27_CALLER_SHA)
            remaining27_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(FRESH16_OUTPUT):
            bound_inputs = fresh16_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=FRESH16_ENVELOPE_SHA,
                                            pins_sha256=FRESH16_CALLER_SHA, recovered=[])
            envelope = fresh16_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(fresh16_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', FRESH16_CALLER_SHA)
            fresh16_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        if root == Path(REQUIRED10_OUTPUT):
            bound_inputs = required10_inputs_api['Inputs'](root)
            envelope_args = SimpleNamespace(caller_envelope_sha256=REQUIRED10_ENVELOPE_SHA,
                                            pins_sha256=REQUIRED10_CALLER_SHA, recovered=[])
            envelope = required10_inputs_api['bind_publication_envelope'](bound_inputs, envelope_args)
            assert envelope == json.loads(required10_envelope_raw)
            original_pins = bound_inputs.document('source_pins.json', REQUIRED10_CALLER_SHA)
            required10_inputs_api['validate_enveloped_caller'](
                bound_inputs, original_pins, envelope, original_pins['target_order'], envelope_args)
            return bound_inputs
        return ordinary_inputs(root)
    publisher = dict(publisher)
    publisher['Inputs'] = inputs_for_original_group
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_after322_groups']) == 43
    for group in c['accepted_after322_groups']:
        label = group['label']
        assert label not in seen_groups
        seen_groups.add(label)
        root = Path(group['original_output'])
        assert root.is_absolute() and root.parent == Path(os.environ['RUNNER_TEMP']).resolve()
        assert str(root).startswith('/home/runner/work/_temp/d13-')
        assert root not in {out, Path(base_recovery['original_paths_preserved_under'])}
        assert not root.exists() and not root.is_symlink()
        root.mkdir()
        raw_records = {}
        for member, pin in group['records'].items():
            data = public(pin)
            raw_records[member] = data
            put(root, member, data)
        master = json.loads(raw_records['strict-object-verification.json'])
        pins = json.loads(raw_records['source_pins.json'])
        for pin in group.get('evidence', []): public(pin)
        receipt_manifest = json.loads(raw_records['receipt_manifest.json'])
        assert receipt_manifest['status'] == master['status']
        assert receipt_manifest['source_commit'] == master['source_commit']
        assert receipt_manifest['completed_targets'] == master['completed_targets']
        for member, expected in receipt_manifest['sha256'].items():
            assert member in raw_records and digest(raw_records[member]) == expected
        assert digest(raw_records['strict-object-verification.json']) == group['master_sha256']
        assert digest(raw_records['source_pins.json']) == master['manifest_sha256']
        assert master['status'] == group['original_master_status']
        assert master['source_commit'] == group['original_source_commit']
        assert master['modules'] == pins['modules']
        assert len(master['modules']) == group['original_dependency_count']
        assert master['compiler_sha256'] == c['expected_compiler_sha256']
        assert master['checker_sha256'] == c['expected_checker_sha256']
        assert master['checker_commit'] == c['checker_source_commit']
        assert master.get('LEAN_NUM_THREADS') == '1'
        for module, old in master['modules'].items():
            assert module in ctx['modules']
            assert pair_tuple(old) == pair_tuple(ctx['modules'][module])
        originals = publisher['Inputs'](root)
        assert originals.document('strict-object-verification.json', group['master_sha256']) == master
        assert originals.document('source_pins.json', master['manifest_sha256']) == pins
        assert group['modules'] and set(group['modules']) <= ADDED
        for module in group['modules']:
            assert module not in recovered
            row = ctx['modules'][module]
            actual = master['targets'][module]
            binding = pins['targets'][module]
            spec = group['pairs'][module]
            index = pins['target_order'].index(module)
            assert actual['status'] == 'passed' and actual['stage'] == 'complete'
            assert json.loads(raw_records['target-' + str(index) + '.json']) == actual
            provenance = row['provenance']
            if module == 'P196.UniformSixRelaxationProbe.SeventeenTenRowGapProductCycle':
                # Preserve this original nested provenance schema unchanged.
                assert provenance['original_master'] == group['records']['strict-object-verification.json']
                assert provenance['original_target'] == group['records']['target-' + str(index) + '.json']
                master_hash = provenance['original_master']['sha256']
                target_hash = provenance['original_target']['sha256']
            else:
                master_hash = provenance['master_sha256']
                target_hash = provenance['target_sha256']
            assert master_hash == group['master_sha256']
            assert target_hash == digest(raw_records['target-' + str(index) + '.json'])
            assert row['provenance']['source_commit'] == group['original_source_commit']
            assert row['provenance']['receipt_commit'] == group['original_receipt_commit']
            assert row['provenance']['selector'] == ['targets', module]
            assert actual['source_sha256'] == binding['source_sha256'] == row['source_sha256']
            assert actual['object_sha256'] == row['object_sha256']
            assert binding['source'] == row['source'] and binding['object'] == row['object']
            assert binding['imports'] == row['imports']
            assert spec['object_sha256'] == row['object_sha256']
            assert spec['object_bytes'] == row['object_bytes']
            source = public(spec['source'])
            assert digest(source) == row['source_sha256'] and len(source) == row['source_bytes']
            assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
            encoded = public(spec['encoded_object'])
            compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
            if spec.get('gzip_sha256') is not None:
                assert digest(compressed) == spec['gzip_sha256']
                assert len(compressed) == spec['gzip_bytes']
            with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
                obj = stream.read(OBJECT_LIMIT + 1)
            assert 0 < len(obj) <= OBJECT_LIMIT
            assert len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256']
            src = payload / row['source']
            if src.exists():
                assert module in ADDED  # preserve any already staged exact accepted source
                assert src.is_file() and not src.is_symlink()
                assert src.read_bytes() == source
            else:
                put(payload, row['source'], source)
            object_path = put(payload, row['object'], obj)
            hardlink(src, root, 'payload/' + row['source'])
            hardlink(object_path, root, 'payload/' + row['object'])
            assert actual['source'] == str(root / 'payload' / row['source'])
            assert actual['object'] == str(root / 'payload' / row['object'])
            for key, prefix in [('build', 'strict-build-'), ('replay', 'official-same-object-replay-'),
                                ('endpoint_audit', 'audit-imported-endpoints-')]:
                action = actual[key]
                assert json.loads(raw_records[prefix + str(index) + '.json']) == action
                assert action in master['actions']
                assert action['exit_code'] == 0 and action['status'] == 'passed'
                assert action['wall_timeout'] is False
                assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
                assert action['address_space_limit_bytes'] == 8 * 1024**3
                assert action['LEAN_NUM_THREADS'] == '1' and len(action['cpu_affinity']) == 1
                assert action['cwd'] == str(root / 'payload/sources')
                assert action['LEAN_PATH'] == str(root / 'payload/lib')
                assert action['log'] == str(root / (prefix + str(index) + '.log'))
                if key == 'build':
                    expected = [master['compiler'], '-j1', '-DwarningAsError=true',
                                '-o', actual['object'], actual['source']]
                elif key == 'replay':
                    expected = [master['checker'], module]
                else:
                    expected = [master['compiler'], '-j1', '-DwarningAsError=true',
                                str(root / ('AuditTarget' + str(index) + '.lean'))]
                assert action['command'] == expected
            checked = publisher['new_target'](originals, pins, master, module)
            assert checked is not None
            assert checked['axioms'] == actual['axioms'] == row['provenance']['axioms']
            assert checked['selector'] == ['targets', module]
            recovered[module] = {
                'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
                'object_bytes': row['object_bytes'], 'master_sha256': group['master_sha256'],
                'target_sha256': target_hash,
                'original_master_status': master['status'], 'original_output': str(root),
                'selected_raw_target_and_actions_unchanged': True,
                'source_object_same_as_original_accepted_bytes': True,
                'old_compiler_calls': 0, 'old_replay_calls': 0,
            }
        originals.unchanged()
        original_contexts.append(originals)
    assert set(recovered) == ADDED
    local_helper_raw = public(c['local_original_scalar_copy']['helper'])
    assert digest(local_helper_raw) == LOCAL_HELPER_SHA
    local_helper = runpy.run_path(str(repo / c['local_original_scalar_copy']['helper']['path']),
                                 run_name='fixed_local_original_scalar_copy_only')
    local_recovery, local_unchanged = local_helper['restore_local_original_scalars'](c, repo, payload, out)
    assert local_recovery['status'] == 'TWO_ORIGINAL_LOCAL_SCALAR_PAIRS_COPIED_NO_PROOF_CALLS'
    assert [x['module'] for x in local_recovery['modules']] == c['local_original_scalar_copy']['module_order']
    assert local_recovery['original_provider_reads'] == local_recovery['proof_calls'] == 0
    # Preserve the exact prior384-to386 selective-helper contract inside the independently checked full440 wrapper.
    dual_helper_raw = public(c['selected_hosted_dual_copy']['helper'])
    assert digest(dual_helper_raw) == DUAL_HELPER_SHA
    dual_helper = runpy.run_path(str(repo / c['selected_hosted_dual_copy']['helper']['path']),
                                run_name='fixed_selected_hosted_dual_copy_only')
    historical_publisher_raw = public(c['historical_publication_helper'])
    assert digest(historical_publisher_raw) == HISTORICAL_PUBLICATION_HELPER_SHA
    dual_c = dict(c)
    dual_c['accepted_context'] = c['base386_context']
    dual_c['modules'] = base386['modules']
    dual_c['publication_helper'] = c['historical_publication_helper']
    assert {k for k in c if dual_c[k] != c[k]} == {'accepted_context', 'modules', 'publication_helper'}
    dual_recovery, dual_unchanged = dual_helper['restore_selected_hosted_dual'](
        dual_c, repo, payload, out, base_recovery)
    assert dual_recovery['status'] == 'TWO_ACCEPTED_HOSTED_PAIRS_COPIED_NO_PROOF_CALLS'
    assert set(dual_recovery['selected_modules']) == DUAL_MODULES
    assert dual_recovery['original_provider_requests'] == dual_recovery['compiler_calls'] == 0
    assert dual_recovery['replay_calls'] == dual_recovery['audit_calls'] == 0
    adjacent_helper_raw = public(c['selected_hosted_adjacent_copy']['helper'])
    assert digest(adjacent_helper_raw) == ADJACENT_HELPER_SHA
    adjacent_helper = runpy.run_path(str(repo / c['selected_hosted_adjacent_copy']['helper']['path']),
                                    run_name='fixed_selected_hosted_adjacent_copy_only')
    adjacent_c = dict(c)
    adjacent_c['accepted_context'] = c['base405_context']
    adjacent_c['modules'] = base405['modules']
    adjacent_c['publication_helper'] = c['historical_publication_helper']
    assert {k for k in c if adjacent_c[k] != c[k]} == {'accepted_context', 'modules', 'publication_helper'}
    adjacent_recovery, adjacent_unchanged = adjacent_helper['restore_selected_hosted_adjacent'](
        adjacent_c, repo, payload, out, base_recovery)
    assert adjacent_recovery['status'] == 'ONE_ACCEPTED_HOSTED_PAIR_COPIED_NO_PROOF_CALLS'
    assert set(adjacent_recovery['selected_modules']) == ADJACENT_MODULES
    assert adjacent_recovery['original_provider_requests'] == adjacent_recovery['compiler_calls'] == 0
    assert adjacent_recovery['replay_calls'] == adjacent_recovery['audit_calls'] == 0
    # Stage only the9 original36-required sources; no accepted source is compiled.
    for module in NEW:
        row = c['targets'][module]
        data = public({'path': row['public_source_path'],
                       'sha256': row['source_sha256'], 'bytes': row['source_bytes']})
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', data.decode(), re.M) == row['imports']
        put(payload, row['source'], data)
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 1069
    for name, pin in expected_files.items():
        path = payload / name
        assert path.is_file() and not path.is_symlink()
        assert pin.get('bytes') is None or path.stat().st_size == pin['bytes']
        assert sha(path) == pin['sha256']
    expected_objects = {row['object'] for row in ctx['modules'].values()}
    actual_objects = {path.relative_to(payload).as_posix()
                      for path in (payload / 'lib').rglob('*.olean')}
    assert expected_objects == actual_objects
    def unchanged():
        base_unchanged()
        local_unchanged()
        dual_unchanged()
        adjacent_unchanged()
        for original_input in original_contexts:
            original_input.unchanged()
        for path, (expected, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected
        for module in ADDED | LOCAL_MODULES | DUAL_MODULES | ADJACENT_MODULES:
            row = ctx['modules'][module]
            assert sha(payload / row['source']) == row['source_sha256']
            assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {
        'status': 'EXACT_438_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base322_recovery': recovery322,
        'accepted_context_sha256': digest(context_raw),
        'base439_context_sha256': digest(base439_raw),
        'base438_context_sha256': digest(base438_raw),
        'base427_context_sha256': digest(base427_raw),
        'base426_context_sha256': digest(base426_raw),
        'base425_context_sha256': digest(base425_raw),
        'base424_context_sha256': digest(base424_raw),
        'base421_context_sha256': digest(base421_raw),
        'base420_context_sha256': digest(base420_raw),
        'base414_context_sha256': digest(base414_raw),
        'base412_context_sha256': digest(base412_raw),
        'base411_context_sha256': digest(base411_raw),
        'base409_context_sha256': digest(base409_raw),
        'base408_context_sha256': digest(base408_raw),
        'base405_context_sha256': digest(base405_raw),
        'base404_context_sha256': digest(base404_raw),
        'base398_context_sha256': digest(base398_raw),
        'base393_context_sha256': digest(base393_raw),
        'base390_context_sha256': digest(base390_raw),
        'base388_context_sha256': digest(base388_raw),
        'base386_context_sha256': digest(base386_raw),
        'base384_context_sha256': digest(base384_raw),
        'base382_context_sha256': digest(base382_raw),
        'selected_dual_recovery': dual_recovery,
        'selected_adjacent_recovery': adjacent_recovery,
        'recovered6_inputs_sha256': digest(original_inputs_raw),
        'frozen49_inputs_sha256': digest(frozen49_inputs_raw),
        'frozen49_envelope_sha256': digest(frozen49_envelope_raw),
        'remaining46_inputs_sha256': digest(remaining46_inputs_raw),
        'remaining46_envelope_sha256': digest(remaining46_envelope_raw),
        'remaining45_inputs_sha256': digest(remaining45_inputs_raw),
        'remaining45_count_api_sha256': digest(remaining45_count_raw),
        'remaining45_envelope_sha256': digest(remaining45_envelope_raw),
        'remaining43_inputs_sha256': digest(remaining43_inputs_raw),
        'remaining43_envelope_sha256': digest(remaining43_envelope_raw),
        'remaining42_inputs_sha256': digest(remaining42_inputs_raw),
        'remaining42_envelope_sha256': digest(remaining42_envelope_raw),
        'remaining40_inputs_sha256': digest(remaining40_inputs_raw),
        'remaining40_envelope_sha256': digest(remaining40_envelope_raw),
        'pilot_ninth_inputs_sha256': digest(pilot_ninth_inputs_raw),
        'pilot_ninth_envelope_sha256': digest(pilot_ninth_envelope_raw),
        'remaining33_inputs_sha256': digest(remaining33_inputs_raw),
        'remaining33_envelope_sha256': digest(remaining33_envelope_raw),
        'profile_pilot_inputs_sha256': digest(profile_pilot_inputs_raw),
        'profile_pilot_envelope_sha256': digest(profile_pilot_envelope_raw),
        'remaining29_inputs_sha256': digest(remaining29_inputs_raw),
        'remaining29_envelope_sha256': digest(remaining29_envelope_raw),
        'remaining28_inputs_sha256': digest(remaining28_inputs_raw),
        'remaining28_envelope_sha256': digest(remaining28_envelope_raw),
        'fresh16_inputs_sha256': digest(fresh16_inputs_raw),
        'fresh16_envelope_sha256': digest(fresh16_envelope_raw),
        'required10_inputs_sha256': digest(required10_inputs_raw),
        'required10_envelope_sha256': digest(required10_envelope_raw),
        'remaining27_inputs_sha256': digest(remaining27_inputs_raw),
        'remaining27_envelope_sha256': digest(remaining27_envelope_raw),
        'base377_context_sha256': digest(base377_raw),
        'base375_context_sha256': digest(base375_raw),
        'base373_context_sha256': digest(base373_raw),
        'base369_context_sha256': digest(base369_raw),
        'base368_context_sha256': digest(base368_raw),
        'base367_context_sha256': digest(base367_raw),
        'base365_context_sha256': digest(base365_raw),
        'base357_context_sha256': digest(base357_raw),
        'local_original_entries_sha256': digest(local_entries_raw),
        'local_original_recovery': local_recovery,
        'hosted_accepted_pairs': 438, 'qualified_local_original_pairs': 2,
        'local_original_warning_as_error_flag_recorded': False,
        'local_hosted_receipt_invented': False,
        'base353_context_sha256': digest(base353_raw),
        'base349_context_sha256': digest(base349_raw),
        'base347_context_sha256': digest(base347_raw),
        'base342_context_sha256': digest(base342_raw),
        'base322_context_sha256': digest(base322_raw),
        'base326_context_sha256': digest(base326_raw),
        'base328_context_sha256': digest(base328_raw),
        'base330_context_sha256': digest(base330_raw),
        'base331_context_sha256': digest(base331_raw),
        'base333_context_sha256': digest(base333_raw),
        'base334_context_sha256': digest(base334_raw),
        'base335_context_sha256': digest(base335_raw),
        'base337_context_sha256': digest(base337_raw),
        'profile334_context_sha256': digest(profile334_raw),
        'base339_context_sha256': digest(base339_raw),
        'copied_original_pairs': 322, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted440-mixed-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
