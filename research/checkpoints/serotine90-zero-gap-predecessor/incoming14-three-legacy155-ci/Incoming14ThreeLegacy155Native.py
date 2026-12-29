#!/usr/bin/env python3
"""NOT_EXECUTED three-target legacy155 successor; activation belongs to Root.

Read all pinned UTF8 inputs from the checked-in cache; no Git blob API.
Restore155 accepted donor objects without replay; preserve completed legacy110 custody.
Preserve eight artifact-only copies and seven prior Git-publication receipts.
Check only three unfinished modules after the measured two-module acceptance prefix.
Every compile, official-checker and full imported-audit acceptance gate remains.
"""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import platform
import re
import resource
import shutil
import signal
import subprocess
import tempfile
import time
import urllib.error
import urllib.request

EXPECTED_REPOSITORY = "taco-jpg/p196-algorithm"
EXPECTED_TARGETS = [
    ("P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts", "b90e1149d11ce3f378ccbfc70eb172a02e564f55", "03a7198af9b2a22d38b223716b8dc2528252de15"),
    ("P196.Direct196Nongrowth.Earlier000S12IncomingFourth", "1e20ced5ade2333851ac08f142c638e351f9910a", "70432a624209729d95e71fefe84317af518803bf"),
    ("P196.Direct196Nongrowth.Earlier000S12ActualIncomingFourth", "9462aa6c48aef13c06157c932a4ad638daaf7968", "aa12280e4928c42d60f4b8e67264bde31d85b174"),
]
EXPECTED_PENDING_GIT_COPIES = []
EXPECTED_PROVIDERS = [
    ("P196.Foundations.LychrelDigitSums", "8a865176625283648a8a20dd2411ed77670eb0a2", "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4", "accepted_artifact"),
    ("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction", "bddb63494cb05566e4013ecc37bb0ad00c35c7d6", "d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFourIncoming", "946becb8c671ab35f0638aba7849dfdbdffbac8f", "0d25bbda04be363dc91284a5226ebdfb47484097811583283dc032dafd4302ca", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming", "d7a6e65390554fa0c9570c724320399ecabaf276", "00955e12c3562add5753eb25cf8f2dcffd9463ba36a8d797440f7a08e05fa401", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFourActual196", "066b201f91baf1bd4a2b16d8208ce4440ab515b5", "c59e55b2a94db1c845ccc4f117bec4813b71e2bc5164708fcb981df8708c4abb", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFourFourth", "2a116bd2160518e8f584bdc4ad69204a6c7c3101", "644da2344081ee4f3213386b36dd86108792355d476fafd3ee3fac2312a7fe15", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000ModularPhysicalWitness", "f14910f9d9a6df758a5445052f4fb5a0a6c031ca", "a54fa5ff288974c8be900d7f040504f40cabbf3be7305ca99062e9a13796267b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000SecondColumn", "7715984300f9dfb4d033f84125ed1ffc09cdb310", "ed627dcd0d0a2c846b17b23865a9c4f10636b9695129dfa8e67150fa3a0cf4ce", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineThirdScalar", "44485d7863d8f066b363706dcf39569b578d6478", "8c410a84ed3af5c3e6242347028f799e5cab6dab2ee5d82c93dfe86c1dc06665", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineThirdColumn", "6cfcbdeec2ed15f40a00dfb6956885ee0b303b6c", "468b1ed005c9e7b11d9865266775a218210e4d6e899040a8a33dd021b75db1c7", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineActual196", "9e8c188bfc9506cf921558fdadd6e4a83e97e7c4", "b65003b6a7d8c36dc9ad28eda8fa51b3601b89f46bb5bc98f42824d977c08451", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalElevenNineThirdScalar", "e1d465fea6c200aff712f8459d71cd8beddb75c7", "45c671c13aa4b527b73cf231914e06245fc02146a177d7134ecf2b4f7f758d62", "accepted_artifact"),
    ("P196.Direct196Nongrowth.EarlierOuterPhysical", "b9ec1999d1ad5106754410f4dadf1aea61a7bac0", "08efe271a956d3aeb59f853157121677152788eb221fbd9d74d4128c7c6a9c0b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalNineThirdGeneral", "c4f4f7d83bf28c7669ae885d467caaaf88e16824", "e82d2314089e81f6a018f08d1131ff7dad9ee7d7ed5c65214f470dd67e19ef91", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalLaterNongrowth", "9b7154c7004fcdc944e412e59c7c32b07e198571", "80cc3a638288dd289030b88b0e011be0d00d7fb1e4eadedfc96368a7add38301", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalNineThirdActual196", "4b3829c2b9e43f0a8bb26db85776fcf9b1486810", "69714b176b963081c31c36ef01ab4c6c6fd8eeaa0c08ef4744bb4a5aa779c3eb", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineActualPredecessors", "87c0307e89b0939d42c5fa24b7e89c05bbf91e2e", "218aad658d0bf7c50fcc2a0f5c699c27b82183dbd82f9ec8440ff75ad83261dc", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineFourthLowerBound", "933bc3a20dcfeae581cf1bbbd52fcadc4b796783", "001e1e1189fce61fa06780a6a211106c418daea08f7857660092860d6453d620", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineActualFourthLowerBound", "fc4e89f93811b5226f86e61fff12520878d01c33", "c9bf6641050303ddb24b3014d8b469460f374f79770b61bb009f5a90a9ef7d4b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100HeadTenThirdNine", "b4ffefff04455b8a1db1be2e8bd56c6b22abbd55", "26fff7d4344aa6e443816d3ad78de977666b55a098c144c19d9bc43d35ef7c95", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourIncoming", "b5c9e317e9e3ac4c60ed3b306898cd663384b31b", "1a25453eb99ffbb307afaf5f273cd828d3ff575a93570bbdc0079eaa114f7fd8", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourReview", "3100153042a43338ed3e521dbeabbc3cc6e6e4fb", "650f77eb72dc7da29e2d3551f2a75b7ba1a00a540d08914e3cc27ceaec3134bc", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness", "28d3cf0d1f574172c355f4bbf67d365c4380cc75", "9fed33dc5cc9a8aff25561cda908941da6f2179a238219a37969c7d645c6acdb", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation", "d5eb821701c18fbe68705bd45be3c37ca6cc1d4a", "b2ed8463029b8d6f18fb432804d71ce27579fa0ef845f0be8e6d183859932739", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000NineFourthScalar", "614fd313d9ee8ef9744692255eb45f780f525844", "c4b9d8b7726c3f7bf0f7d7d4b6509bd1599b99dd095bdd8a99451aabffb5cdc4", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000NineFourthPhysical", "795961937c609be2828326e147ddd5a9f3f5fe96", "2c5472b7df9e0745c3cdac79055fdb1c586cdcfd60d8d39fd59e12f4b566f9a1", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100NineFourth", "a73789666096e29412b5e9493ddc15a23b01e102", "4e5b00b7a1978a277f14ba74dcd5d653e359f1ea1f7af861b9cb90cc9aecff77", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness", "383d2f15ff3fc944f184b607f74494cbd2960a52", "3fda96a98bbed023dcdb505f4cd734b87d310559e864599303a0b617e04040a8", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction", "9f71145a5dccf1b5f1fbe51b4e3bd0f22107997c", "08565875794fe6929f8d38daade4c808ec2122bf5033ea63f42b91acc4ce6c25", "accepted_artifact"),
    ("P196.Direct196Nongrowth.GrowingHighZeroPredecessorBound", "b16ced14736a4ce7b5ca1bf4799c56bb88194038", "39b645d0a12b1faad3369702e70455dafb34e3b19bb348dfb694aaa7d8d6c851", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourSevenColumnObstruction", "7613fdf10663c735fd9f7c562d49aed3440208af", "f15ab4241354f50adb002686d4e1cf19ca96ee220c48481c71192e5c203af013", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000AncestorFourthScalar", "385c94d1f8f919f1903116f60b62cbb08e5b550d", "a02546ce0d45b3cd557282659e27aa9c4dcdb16b7fd569340f81547ac3bd0500", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical", "4d5bbe672174c03503b875c18067dcbb9d42b8fa", "8ee810a17def2bde1cdb8403cdda2c89d673b5d82c432fccc089054dbc08be36", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth", "213cbd1374fa1d662455666fbae6c0f187271cfc", "3f027305b1e7edbb2a6561430dfff83eed21f3eaa5fc7c257139ae6bf7150e6b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar", "55e290350fef55af166dbd847b9ae476cf0de343", "307bd1c4efc1e75b9580afa053722f1ca8d65dedcac55770b5dfe074be4c09ae", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100FourAncestorWitness", "d301dd35b9f0ca5e949773906c411a038d548e58", "e23cdbc12fd34cbfe63ff2c8573cca7248e76b0b08fa49149bf06002394db360", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFifteenFourthBound", "b4b2a7eeb0675b6186bf0412866ce74fb6e769b2", "40bcb683de4f3e81e010d7d99ae6c811c3c0258a93a3fcca54149cb99266e9e7", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction", "7108dbaff69b0d3fc85bdc4ae66f112df61a0cf8", "54f71dcaa27db608051cc3217b5369bbf02fa6122e6949c7595178594f74b499", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical", "fb84f6b123cd823ca3519a8d98d437a95a47af43", "8377d566a464262c4bb8bd7527a57b210baf1274708c217e3b3aa3c2ad342a20", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100FourthLow", "0ec33cc32ec20456963d033c62c07ccef0ff5520", "9e04d44749fbb4065f89465b5be03f41a0d0ccad5f72ca9dd323943e618186e9", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenIncomingGrowth", "9d34740a24e3317985c0a284b63a310eeb4a2fc1", "2c7e1dff0bf1775b148d46eddfe4af97aac160602c3675e6aea33f66d864d754", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourNongrowingObstruction", "ee60bfbc80b91e215f2872d5e8640adad9a30bf4", "645393992e767ae0599cdb9b69341ee0ff1a58950fc21c990c370172d6bed29d", "accepted_artifact"),
    ("P196.Agent104P620Witness.PrefixCertificate", "ad2f0d745b82ac796e7008894254f753ee396817", "3e3da072918e47138b09d3844b06d6d8945620805b5516a47c3ccdc1bcc11278", "accepted_artifact"),
    ("P196.Agent104P620Witness.PrefixInverse", "c9ba79545ec486297946c418014190f1e6f3a1f0", "d779a5706f135900b3e3020bfa39db83b1a95714706f1433af64befa24ed95cc", "accepted_artifact"),
    ("P196.Agent104P620Witness.LongRowsBase", "431a6c7377bffbf8e1e0f8fed58c025b791c7f7e", "2f7b1c2642209bb72f042266b06973bc554a5aff23b7bd10add34380a83ddca5", "accepted_artifact"),
    ("P196.Agent104P620Witness.FastInverse", "a5e80f654296ce09aae0d129ece2f3448e74c8b4", "f522f5c7b5b2cab22727ebf65aa41b40f38b4fef402fa9122e4471ebf5cde6f8", "accepted_artifact"),
    ("P196.Agent104P620Witness.FastRowsBase", "9758211e88204abc6b892f460bf6c0dac386c406", "0445899cef56f19924247ff14cbcfde8b738c928118ac2753860ed9a884f2fe3", "accepted_artifact"),
    ("P196.Agent117P2641.Agent124FastPred", "33e346f1b60ada17e1a47e9aa2138b3cdbdcb1b8", "272cd17aa36f824543bc30c0f50e7ab45c18255fe2a378a5ebc37f538a2f31dc", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapA", "214ad919e544f1f0c7b1ceaf873cc497da4e50b9", "d276f585a7e5f5b2578ed4c0bccf46aba0acd061cd0b5d6b0e44440a72ab5e5d", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapB", "e814090f9c39f35c99f4eef0abdaa6bdd4c298f3", "30d530fba92056a84014b19e3f0a8eecf05e87e3ab475ffb229072a9beeacbca", "accepted_artifact"),
    ("P196.Agent104P620Witness.ActualPrefix", "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647", "9c5fe30a4f93795dd654a0b8366a608b588fb007d7d984142d85902dd855de16", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapBActual", "a7c8d8e6d3e1d7e53f594e863488e070820c9af6", "3c796a8fa312eacd64583acd24ab37508eb98e2e65581aeaa5093b98e455f31c", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapAActual", "2d330a5f8887f3d3f84233a6f942c7d4e0ab6a1b", "0d8afda527ef3a23c42ee1be38d23d286d64a0ba3e8a17d24a2782b227ab0cb3", "accepted_artifact"),
    ("P196.Agent104P620Witness.PalindromeBridge", "0d9ed78cb9e12252b4e6564e61e362d4a36b5f81", "9dd932cb8bd3371a40736759050e85dcc96438fbc44c34623de628d476980890", "accepted_artifact"),
    ("P196.Agent104P620Witness.ShortBoundary", "122f92db189b242d8cb2d2ebeff7f0db28f77f34", "a3a69b971ddfe891cf7629ae9ea7780b5bcfe3ce617bcb68559a32ab80244dd6", "accepted_artifact"),
    ("P196.Agent104P620Witness.Agent124PrefixK", "9d68408664dbc5d4f2ef39015b5cb0cbb7a37397", "4e0e3c8241a7204f46211cb5180c6c6570b924716c73810964198f578dfb4d19", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapBWhole", "f7048144dff964a3e9a70cb44b13dd24a2e8be42", "b58095c4a95a9287987843098093d8dce62b69e0c365e30b6b26ea5d6ae5b6cd", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapAWhole", "3006b70420fca0f6586c3bdf5c115c78d91f2914", "c4b706f52b5e2a741117a32aea68d43fe73f7e35e31fba76eafeb0e4b666139d", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapAImageWidth", "4f3317f307c3b922ab4778abea36368dc8cbc1e6", "0ce9fb9b586971217d23d65b008e65042e68882eb2ff2106a353e37196e44771", "accepted_artifact"),
    ("P196.Agent117P2641.Agent124PrefixR", "187ee398deddde7422de05ac3a197655e6cb774f", "6fe5615e4fd1b9fb7a385654770c5394dd0bb5fbf0f88f06af1776a6d9f90b7b", "accepted_artifact"),
    ("P196.Agent117P2641.Agent124CodeCert", "f1234771c7942a5af9dc0f08731f2f2c1e9818c0", "c8d2a48fd98fbad991315a54cc918e8bb24281412c29dd45f5c5740c5509a395", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Data000", "e67df34f67fd8800f7549e0733b242be34324fb2", "febfc46adde892a1576cb43af4c004958fae00c8a630e8509833be59add95063", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Data001", "e8fc3151f65252daa0b29411f66444c55aeef128", "72522f9a246da35088a2141ce3793ac01ebad90f0d56a99ea2bde8394c7d97b5", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Tree", "46db660016cf59b08212b170d08a1fcf6f1dd273", "4118c012b2cccc8a4d65e69a1d80999f8ad62c7553538f79c9e8b57deedf6f74", "accepted_artifact"),
    ("P196.Agent117P2641.Agent124LeadOne", "a4124680dba7cca16a68fee3c91d84381c9a7237", "2b7d980295b37489d8325f3a8d39039335d164ea1022892f8d0ccf059d738dd5", "accepted_artifact"),
    ("P196.Agent117P2641.Agent124PrefixL", "17fc2a9f8d1c60db1e86e4edeca3e4ef02470b50", "ecf18abb69279ba955decba9ba45582b71a709a23eeb91fe8f2a061b67b5ac7c", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.Agent124Forward", "81b4aa1677282a13aea40acec8a3209b0664ba31", "12a647c550d88b4ccaf09a6a6bd6cfcfbfedf19fdbdc8d5faef55f2d89a1a0ca", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Fwd000", "b0352393da7bf068b1c34e1b3d24d9bdc00325ed", "a23de947b60f5e18230ed9013b1aa7d546a40bb82509dc24fd32a2ce53d88188", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Fwd001", "8dfcf714a7cc5c5e8528238360ab1e5a4f15e044", "ce2e0d336e5e6da46b38a87a716f168bb1d417ef43974e498301f287ae885d22", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Fwd002", "6594ac38d1364dc501ede6d145ce84939dc059f3", "0923f24ae7163211930fdac65ba5e3b49c04aaa68f76572d7c312cbd0bce9268", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Fwd003", "8c2f10fa78445b118ca89ea0c9484f356c2f7c89", "1578f59bee05a454d2d9e26efeff76e9ee4a7d16f4003ec5721c62d61fd047e7", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Branch", "67c568fe4700c5ba9fbd028071e4b85a37145055", "06f9dc53459f00628959e97653762ec8a93e20902d6fd0ee08382dc8ed524394", "accepted_artifact"),
    ("P196.Agent124ForwardInvariant.A124W3Final", "1a0a060799de7456027e361da08047cc64fc0e4a", "a5fae2649b3a64d32726e21c08eec19abc7f933618373a4043f9648ca5cd70de", "accepted_artifact"),
    ("P196.Direct196Overflow.ForwardPrefix", "184ab69243849aff1ccc1cf83d5f2e69abb19f5d", "e590dbdcccdb717c69f66beb65e9f0606a2a2f2f1f2c5de108ff309bcdde463a", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix11011", "085a86eff75bbd18807770be658814d3b741b576", "399e6d65385a8823cb8c366773a8e793d54213feacead8b44dca9700b56fbbcd", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix1011Fifth", "fe56b9aae5973708ab4af09008ea250e7e4fca87", "a5b88e4d1f34e8e452ce60ddbdbbb9b74ecd302c0c1abb4d777b899e19cdb265", "accepted_artifact"),
    ("P196.Direct196Overflow.Boundary", "adb61fec6fec5a9fcfb94dd483ba9e0bd8b100b5", "7058f5c95198fe23d124991ce60fcb1efc079349158abdf2febbff47a3f5fa33", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix10101SixthData", "2103dccd8b22ce7adb7c0e82ef16f4b4e1782d83", "c3cca5775db795277dc0544dbb2a5ee0e13711bc24ed7a8b712ae643a185631c", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix10101SixthRows0", "4617461d210541bda3094e7dc586d5decc2b1453", "af8124d147683cdbbc97beb3566db97ae71d1fc5dd4103f9f1bcc157aebe5d3a", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix10101SixthRows1", "442d5d7b2930f9c7804d2822800bd53366f46db2", "3fb85527fd4f003865be4ad40afde1e2375ca274adaed0ca4f95e3ccd5259477", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix10101SixthRows2", "3dc372dc09acd64384350977a64f7a0799687a9c", "cbd6386b30c3e0b80b914813feb5314cc32b3ddbdc808a3959dbcac930caa23e", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix10101SixthRows3", "ddd7893f879d3d56fea525ec7cbc931c72c3928c", "79ad460db50182acee30b47f380bdcabb96fabe1825e7372570d6adefaae8cbe", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix10101SixthShort", "0b084cae48937cab6b94138e7a53aaa48b44c8c9", "c0305807e20ad46ebb77379208bb3408bad67fe4613f7c71ffdb70c0434ad1ea", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix10101Sixth", "28f39d78d849b526ea8fb17e7528b9cb2382a446", "c3e54ad939958a5070d50eb00a8a3f6d4a755d3fd1ef668dc34301e453a90908", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix1100Sixth", "2a085a7e3511a3a5facc7bf6b83eb9a393201875", "d1cca0ed11ac171fc85f568cd39467cde14b1b8ca3699d1d0dbdd53e2c855a65", "accepted_artifact"),
    ("P196.Direct196Overflow.DigitBoundary", "79304b62939c62bab5aca62bac2b9c192f97aee6", "d6581143e2bbc07aa0932c0eb3eeb59fd7e236d7a7c1de96fa82afc4ec5bec72", "accepted_artifact"),
    ("P196.Direct196Overflow.SixthBoundary", "90ee5ee4743eaaaec8e2627df1a1d48e0d5a79a4", "02bc254caf7f30e4a21e09df5807c820fe161688118fc1db8dfc3cad7b70a7c1", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhData", "d8c0c4c0531ff03ef67228712110a075794d4de0", "0cd3499ddc40466f591e542fcbbe5037a5e9916700c7925c9c44415a4cafc43b", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows0", "54f9178add19c4d6a912ca3739c15c6b4ba7c205", "25921bcb9dfc0a6ba044191093b256ca2bd01d0cd7ab5d39deff0ccd546bca65", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows1", "5e0beadac0e986a293f98d26194093a6787cd423", "1f07091ad022f1921379805267c08f0233862ed24b516b8047c5b98199c49063", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows2", "d30128edc58eab72312ae0125ee74b2add4b5792", "6cfede0565f4862c0905f568699e82104ca507ee2244c141bc42648173ef278e", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows3", "a89eaf32005c16ef30a5196c857456586fd8671a", "30041253b5c4595f3f0782775f3824517a914437dfe6a08b42361973c1cfdc87", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows4", "441a6fd6f1d1250f4d7219bf944ca132ae8da73d", "150dd40cf31401b8ec3fc9922097ace3501422d0ed8c625b7ee0e2a9b9de029b", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows5", "aaa3ddc1a213620155a297549013450f201bab51", "b921b9b8d17d68eddc0addcf6c4d4ca41d187961559a6ef999b093f458892ad7", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows6", "8f1268138e2386547d9516b6b16b4ded6f1af7a9", "98128482dcf38058c7616a05b03ba28410372c8c8cdc7ba90a72ccddeeb310e6", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows7", "35e7ea70c8e25a814fcb0454cd20a1c051dc9755", "f21722f2f119e545adf144500f9ccb3ac5b4a2dff613e1bc58ab663d2aaefc12", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows8", "df10b2aa1cb600d2aaf8091dd9cd04504124007b", "fdef1e141e4fcff9510510b9a746f6f6f0365473753b11ada8ff32c3ea1d5c78", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows9", "4f16e3460b68a51af270c24393840d2d68c01a5d", "e326a5f0d993035c2d0a5b77c2e918b611a63341ff9732fae11fc5917d87113a", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows10", "c044206599adbc82bd5c090bbc78c873e851a3bf", "b3104fc7ecfb53b1eb0374b0dd9c9602c060c48c8f6d722488b41a828e6360a8", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows11", "861e9a9d3c38ae0197330e7d1c0e20b599f70588", "a07ca802870baeb086147378e3b10ba1678f0d912f68b1864906f8253431c8ca", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows12", "57e6940b275fe45b7854f3a7550e50fa9962d7e9", "b9dbd9e3b61b331f179a459b78d8f9919b9b6fba58b509bd5da6bf5615394630", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows13", "24740479aa1ed1c431d73cd6e68c5f9b1da14545", "eb270a2414dda5dee21221300cbb41fefa842308aead77e7645f683566bbde90", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows14", "f677af1c543e8093a8ae54e24f34cd9cea2374ba", "f90e636522e8342071a826a56d12b838f7b2f8bf9157512a501ebcd297d729c5", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhRows15", "fd7ab0f27a72e99a130c2c75d426df87c316f50a", "49d58b9b6ca67bc8a297c18a7991c46121e4b151fedf66dd905da56a58280cd6", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortBase", "9138e08599866d645b920bcc5d8691b69919e1ff", "509866372ac480dff342a6821a407d9dde5a4623e4c500594fc945e390c0918b", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices0", "81426a42290bd0b61bf629087f2e2942df26e212", "3866f2d60c8649d291a353f3168697fd56f7cd048e90c3d7a3f5399dd268872d", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices1", "0f0ba6324a8032f54b94c06f60f1630c854504ed", "18a28b674abb9e4910e5cab535d67d72a6e156387cf2d5c3db9d0ce6914d976c", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices2", "da65982f94dc3be58ef06b623e4a8dfa2b109f8d", "8f58deefcfaf316571517c01e44aecdfb0023ad74cce17f730dad66b42f74711", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices3", "9cbd89568d2bb54a23d7c75aaab3865436ec162b", "6e6a54ab4d32e701628e02d3771e2027e9b35bdfa61d3c4bb58e33bb7d60a54a", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices4", "4a7b213a42c3ac96f838be4dc5af8ed97dee41cb", "15bcafa0aba68ce11f48c36464e7d5c9f8b83b1b72aa465e2060a30bf4416fec", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices5", "4520ab69903d8b6fc06359f393213ce991f1da86", "76e5a093be55c08688dd09f98ad4b7232cd71b37bc1f10ecac172aabea27cfca", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices6", "349ff1a890b885a473247edd34960a90ab44c9f5", "6d69e11c7cd80cba1c9d156562ed8cf9fe4f42eecbf25d5e4c3e8994a9ea4271", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices7", "589913ffb5898462bc38739478040a1c2102c1c1", "5cb30f1066ebfcb73beddb4a7e40dd7b5291d8247f66f68dc2c2dc4c30fbbc3a", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices8", "1def75d3b87ef587ab4d4b499df158f41565761d", "7245abf739ecc9d7cfaa45dd4269726d0e6eac3acdb15113c8714481c50b4f5f", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShortSlices9", "2f6454f3160dca2f1a639b752e13d71a2c878856", "bd93fb1d64be755da77e61e7303fcec1310fbab4d39b09d67014e39beda1ccb0", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001SeventhShort", "675af33f6dff2022fb150e06c6fe7ace47c42b56", "3b313ca466c825da64e30641f59b1fa6a971745157ceb1f33fc5b47222df94de", "accepted_artifact"),
    ("P196.Direct196Overflow.Prefix101001Seventh", "f153da84613ced7e3770a90af4d54efcca61802e", "df96bccaf3c75ed138121c4e8b954165958a866a737e368df7fb1eaba7c68827", "accepted_artifact"),
    ("P196.Direct196Overflow.SeventhBoundary", "845942ebadc3e09a5fad2156a8b59e3ef6332e40", "c2ddf29d6c2a9fd08524950a71e5d36c4957cf3f502ca6745e9dc32810895ec8", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapCoverage", "c46b7fcf083f4211a94258cd1437dc638d50d4e0", "98c6e60618e247fa221520ef54f9ec3d789737c87926ad94f297960e596415f7", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGap196", "489bd194b7c1a1a2c2714ff1032248ce1986a3fd", "343656bc7d8edbf62c4203ff5dd72bde6754c3f72d6a7abb94d23d825f79b8a5", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapBImageWidth", "f07ed0697c495098bf93e8e92252591f32b4f2da", "ec7b4ff67151b33e790b0966736e3fdcfad40295ae5432ed63bd85730da75d69", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGap196Strong", "5503f29dbed759705e966c45db32c060f1ab0415", "63f363eed2f1117df458bcf58f4f193711085bfcfd0a1b51c20e5f5ce4b0f8a9", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapASecond", "a3d206e444ce5e8ae16aa7a206d46fb4bbf0e755", "eee8b5af9b787395ccbd4fb2b4e956baa21a0539b0ea00639c4b026b9aa965d3", "accepted_artifact"),
    ("P196.Direct196Overflow.ZeroGapASecondActual", "0627fd8413ed702cf77112898a4be969d1be6e7b", "9b190849a7eecda3514114915270bb1458f9e4d25e2f63eca1173aa66d6e23e0", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingElevenAncestryCore", "c6b4bb792316ed15672e7df10d2262631a842ff1", "82a9c6217eac00b101e62a3030e32f517a16da23fce4a5a3498f3541ba11c29f", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneGrowingRestriction", "b074a509c085e951b92e16d328cd078e86df54cb", "3be63747c0d0d837fc088b9c567e4454b248a01b3ea9e472303babe3d0f25c88", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness", "712f5034370d4aa45ecdaa613e20390ced9992e4", "8f1508e05d527aab38decf6ed348728174fb7673fa74b807aaae614a9b4c381b", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneLowReturnObstruction", "d3200fc1fea2c0ca59fbb3d8e0749a479959ea12", "950c69d6335321ba82683094f2c881830145b1fd8a23ce29dbdc639df2d227db", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneThreeStepMode", "46267d7e21d8da8b82b68ba4655c30d03528322e", "03b6836484317f5eb373e809b25330b292361eabde033c6182a520d54eda4d40", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneLowFourStepMode", "710c670e9801aca1de8fbd1b0980676cd495e54e", "79c86cd6b0982f0687d80505781cbf341825f0b794359ba78adb3ddb27f6b949", "accepted_artifact"),
    ("P196.Actual196FourteenSourceEighteenBranch", "bf2bf77f938971f4b9025e7a2d661439b103c013", "224fbc9c546e96fbb6595d6cba6b4b2a7a70a2ebb6aaeb8d2dd1baa5b2102b86", "accepted_artifact"),
    ("P196.Actual196FourteenSourceEighteenModes", "06431b802dac784cb73ce9f89df65cac13836f4d", "1a8eb5139a03b99218d15e735346b94b481f83a6228290a39db2342a169a5947", "accepted_artifact"),
    ("P196.Actual196FourteenSourceEighteenRestriction", "52d3a5e6f97e6949db45bbb9921db6dd04dae1ed", "c2504b0f9d8dfefdb248ed00e1ce8cd2bf170c99f23edc2d52235e9cd7976d5e", "accepted_artifact"),
    ("P196.Actual196FourteenSourceEighteenZeroRestriction", "1d4729f3d6b267097a3ee757e03eaf9bd70bc546", "b3df183c56123aa5d443cfd65dd07b2995e79bbe70a964fe69245dc6caf03324", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneLowFourthRowShape", "af317a2d9799fece981211eabb9e7da91ec21e9d", "b933d95d2d49fd6dd10c68a05fa0cb966dca71917091dda3a6169db58a07c5d9", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow", "d555648d57528c5b89e5f6180a7aee4f775e2ce8", "04eeb5de442a6748474e5e3555f5e4bf492990441173ccbb7917b2055fa36e21", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneLowFifthContinuation", "cf1969c90b6985525698ef5e71dd1ca4bea59c8c", "617cc9509b26a5a26f3a5f679c27548489c47ec852dfa70611c10512a3585763", "accepted_artifact"),
    ("P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort", "7b73cfb8088b7985b3c3c164f7a9f712a595bea3", "40c0a6eb2851ecfc13fb95022cba4f5dc8c57f3c7542bb973dbcb20781920e23", "accepted_artifact"),
    ("P196.Actual196FourteenSourceNineReturnSlice01", "32676df3481076f8e3f11f38a98de0791e71511c", "fed505372123155ba8884f5d685945802e73c410aba81a98d20998c1850eedfd", "accepted_artifact"),
    ("P196.Actual196FourteenSourceNineReturnSlice02", "64bbdd4533434957a5d43a76f544ed9daddacbb3", "7ae266911e94d062e53d9bd380203ad0258a642ca00a71aa9ad78c7ef143f39e", "accepted_artifact"),
    ("P196.Actual196FourteenSourceNineReturnSlice03", "bf6ea72174ebcf444e78c7c3650fa047d792c54d", "4b00c642d8c64071fef391c3232de9373d96ea3a6c1b5cca199920847207cff7", "accepted_artifact"),
    ("P196.Actual196FourteenSourceNineReturnSlice04", "5a255b193fb8c5c16af73441f04a151844c13f15", "c02eb9c970419f871370c8f75e0181856e4df02c493f92bbfa3ce6528b6f7978", "accepted_artifact"),
    ("P196.Actual196FourteenSourceNineReturnSlice05", "8d8d557958d24134f4f81794039e78aa48672d59", "861041c0b1746a83acc9732a1beaf8b4337d65348a41816f941a0413030ca914", "accepted_artifact"),
    ("P196.Actual196FourteenSourceNineReturnSlice06", "f8bf561deb36a6f33bef112afcf482007a3b15d2", "191e7d1bf94093c1ebc3a9ed0a014763f0375e0bc19bae6ed127c4998176810f", "accepted_artifact"),
    ("P196.Actual196FourteenSourceNineReturnSlice07", "4454e894f875e08e709939e45b5eb3efc4da2276", "e299464c433456dc641e08a460b142396d3a05fcc4ca1b97ebf379af0fbcf4a8", "accepted_artifact"),
    ("P196.Actual196FourteenSourceNineReturnSlice08", "07935af087cda99459f9b62084bf0a972f8f8c7e", "a107af91878e5098f49d98d2521409bc9bb6974f0f7416a27353a3435f207a56", "accepted_artifact"),
    ("P196.Actual196FourteenSourceEighteenZeroReturnStructure", "618e22904cdfe5b1c7b977622368ec87ecc10c6d", "60661975a440a5afd618e371c476c0048790363ff4ac48dabcb3a91976372a01", "accepted_artifact"),
    ("P196.Actual196FourteenSourceEighteenZeroReturnSourceForms", "c59a81d0e594c2fb18c9b30c5915c3b51dfef181", "0929ac5c2f6150dabc64753c5347845c5b9c748507448a2611ce89cece662a0c", "accepted_artifact"),
    ("P196.Actual196FourteenSourceEighteenZeroReturnObstructions", "aa178bcb64d5e587ab79e8252a01024e76a17812", "f361361d8f9e1bc38457395fa3f43f587e5edccd73fafac8cd298364fedbfdfb", "accepted_artifact"),
    ("P196.Actual196FourteenSourceEighteenZeroReturn", "6c1032c0e691c2d3192a95e7e85767ab700068b5", "6ae5d976d23eba73e5074afe71a953958ae833f422fbb0bc478cc16ee0e718ea", "accepted_artifact"),
    ("P196.Actual196TwoFourteenOuterAncestry", "0519302b2e3985227d3747e9f570c7680c7b1a7d", "a3b2ace354c50b6afc9957ee7ab46c7e490e37afbe74e5ed301922f8d8d8f8f0", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FourteenBinaryIncoming", "38098821c8b1ec0d2833f6fee72845fd06442e7f", "baed770c6a8b0ef4ed2fc8aa37643470d9ffada45cbc2b5b38cb02f5f3bf1d61", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FourteenBinaryActual", "02d41e383ec19cd3f80ea5cfa7eddd437a794090", "4f9ff8d1607647548200e776aefea8d42d1a6ca7ce578a7e654e4e4a5584c696", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderGrowth", "dfc3fbe5c6b7767c5d23d09812ac1d4171c04d14", "2504d8816feda8b715e62967014f9bc2b3c2a5d5fedbdc09e6e94f47d0708523", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FourteenBinaryThirdIncoming", "1e89a65a1aa67a1a219750b2a5939a07b3526fb9", "546aa4b0d532ef3363404f5f58df577b75d1efdf44e2bae9ecf5b82d89285fd5", "accepted_artifact"),
]

def now():
    value = time.time()
    return {"unix": value, "utc": datetime.datetime.fromtimestamp(
        value, datetime.timezone.utc).isoformat()}

def identity(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }

def file_identity(path):
    count = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(count).encode() + b"\0")
    observed = 0
    with path.open("rb") as stream:
        while True:
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            observed += len(chunk)
            sha.update(chunk)
            git.update(chunk)
    if observed != count:
        raise RuntimeError("File size changed during authentication: " + str(path))
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def require_identity(actual, pin, label):
    if actual["bytes"] != pin["bytes"] or actual["sha256"] != pin["sha256"]:
        raise RuntimeError("Byte identity mismatch: " + label)
    expected_git = pin.get("git_blob") or pin.get("computed_git_blob")
    if expected_git and actual["git_blob"] != expected_git:
        raise RuntimeError("Git blob mismatch: " + label)

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        raise RuntimeError("Unexpected redirect from the fixed GitHub JSON API")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=pathlib.Path, required=True)
    parser.add_argument("--observations", type=pathlib.Path, required=True)
    parser.add_argument("--prior-log", type=pathlib.Path, required=True)
    parser.add_argument("--donor", type=pathlib.Path, required=True)
    parser.add_argument("--blob-cache", type=pathlib.Path, required=True)
    parser.add_argument("--cache-index", type=pathlib.Path, required=True)
    parser.add_argument("--evidence", type=pathlib.Path, required=True)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    if not args.execute:
        raise SystemExit("Unexecuted template; explicit --execute requires Root scope adoption.")
    raw_manifest = args.manifest.read_bytes()
    M = json.loads(raw_manifest)
    if M["status"] != "NOT_EXECUTED_NOT_DEPLOYED":
        raise RuntimeError("Unexpected template status")
    if M["repository"] != EXPECTED_REPOSITORY:
        raise RuntimeError("Wrong repository")
    if [(x["module"], x["source"]["git_blob"], x["audit"]["git_blob"])
            for x in M["targets"]] != EXPECTED_TARGETS:
        raise RuntimeError("Target list is not the exact authorized three-module sequence")
    if [(x["module"], x["object"]["git_blob"]) for x in M["providers"]
            if x["artifact_only_pending_git_copy"]] != EXPECTED_PENDING_GIT_COPIES:
        raise RuntimeError("Unexpected artifact-only pending Git copy scope")
    if [(p["module"], p["source"]["git_blob"], p["object"]["sha256"], p["origin"])
            for p in M["providers"]] != EXPECTED_PROVIDERS:
        raise RuntimeError("Accepted provider set differs from the frozen155 objects")
    artifact_providers = [p for p in M["providers"] if p["origin"] == "accepted_artifact"]
    if len(artifact_providers) != 155:
        raise RuntimeError("Expected exactly155 accepted artifact objects")
    if M["prior_run"]["run_id"] != 52493496043 or M["prior_run"]["artifact"]["id"] != 18132892056:
        raise RuntimeError("Wrong accepted artifact generation")
    if platform.system() != M["platform"]["system"] or platform.machine() != M["platform"]["machine"]:
        raise RuntimeError("Donor-compatible Linux x86_64 is required")
    token = os.environ.get("P196_BLOB_TOKEN", "")
    if not token:
        raise RuntimeError("The scoped GitHub token is absent")
    actual_ref = os.environ.get("GITHUB_REF")
    if actual_ref != "refs/heads/" + M["branch"]:
        raise RuntimeError("Wrong research branch")
    if os.environ.get("GITHUB_REPOSITORY") != EXPECTED_REPOSITORY:
        raise RuntimeError("Wrong workflow repository")

    donor = args.donor.resolve(strict=True)
    out = args.evidence.resolve()
    out.mkdir(parents=True, exist_ok=False)
    work = pathlib.Path(tempfile.mkdtemp(
        prefix="p196-incoming14-three-legacy155-", dir=os.environ.get("RUNNER_TEMP")))
    src = work / "src"
    lib = out / "objects" / "lib" / "lean"
    audits = out / "audits"
    for path in (src, lib, audits, out / "logs", out / "api",
                 out / "sources", out / "runtime", out / "prior-run",
                 out / "accepted-sources", out / "accepted-carriers",
                 out / "historical-receipts", out / "frozen-blob-cache",
                 out / "prior-setup-failure", out / "artifact-only-pending-git"):
        path.mkdir(parents=True, exist_ok=True)
    (src / "lean-toolchain").write_text(M["toolchain"] + "\n")
    (out / "template-manifest.json").write_bytes(raw_manifest)
    env = {key: value for key, value in os.environ.items()
           if "TOKEN" not in key and key not in ("LEAN_PATH", "LEAN_SYSROOT")}
    env.update(ELAN_TOOLCHAIN=M["toolchain"], LEAN_NUM_THREADS="1",
               PYTHONDONTWRITEBYTECODE="1")
    result = {
        "schema": "p196.incoming14-three-legacy155-native-result.v1",
        "status": "STARTED_NOT_VERIFIED",
        "claim": M["claim"],
        "claim_fence": M["claim_fence"],
        "claim_owner": M["claim_owner"],
        "started_at": now(),
        "source_commit": os.environ.get("GITHUB_SHA"),
        "source_ref": actual_ref,
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "template_manifest": identity(raw_manifest),
        "prior_run": M["prior_run"],
        "prior_failure": M["prior_failure"],
        "explicit_selected_repair": M["targets"][0]["repair_record"],
        "new_modules": [x["module"] for x in M["targets"]],
        "accepted_provider_rebuilds": 0,
        "accepted_provider_replays": 0,
        "checker_rebuilds": 0,
        "branch_mutations": 0,
        "commit_creations": 0,
        "ref_mutations": 0,
        "native_retries": 0,
        "native_stages": [],
        "modules": [],
        "durable_objects": [],
        "artifact_only_pending_git_objects": [],
        "new_git_blob_api_reads": 0,
        "new_git_blob_api_writes": 0,
        "new_raw_publication_copies": 0,
    }
    receipts = []
    api_sequence = 0
    protected = []
    cached_blob_entries = {}
    cached_blob_bytes = {}
    write_json(out / "RESULT.json", result)

    def persist():
        write_json(out / "RESULT.json", result)
        write_json(out / "STAGES.json", receipts)

    def api_json(method, suffix, label, payload=None):
        nonlocal api_sequence
        if method != "GET" or payload is not None or not re.fullmatch(
                r"/actions/artifacts/[0-9]+", suffix):
            raise RuntimeError("Only read-only Actions artifact metadata is authorized")
        api_sequence += 1
        prefix = out / "api" / ("%03d-%s" % (api_sequence, label))
        body = None if payload is None else json.dumps(payload).encode("utf-8")
        observation = {"method": method, "route": suffix, "started_at": now(),
                       "automatic_retries": 0}
        if body is not None:
            observation["request_bytes"] = len(body)
            observation["request_sha256"] = hashlib.sha256(body).hexdigest()
        write_json(prefix.with_suffix(".started.json"), observation)
        request = urllib.request.Request(
            "https://api.github.com/repos/" + EXPECTED_REPOSITORY + suffix,
            data=body, method=method,
            headers={"Authorization": "Bearer " + token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "Content-Type": "application/json"})
        response_body = b""
        response_status = None
        try:
            with urllib.request.build_opener(NoRedirect).open(
                    request, timeout=M["limits"]["api_timeout_seconds"]) as response:
                response_status = response.status
                response_body = response.read()
            decoded = json.loads(response_body)
            if response_status != 200:
                raise RuntimeError("Unexpected GitHub JSON API status")
            return decoded
        except urllib.error.HTTPError as error:
            response_status = error.code
            response_body = error.read()
            observation["failure"] = "HTTP " + str(error.code)
            raise
        except BaseException as error:
            observation["failure"] = type(error).__name__ + ": " + str(error)
            raise
        finally:
            prefix.with_suffix(".response.json").write_bytes(response_body)
            observation.update(finished_at=now(), status=response_status,
                               response=identity(response_body))
            write_json(prefix.with_suffix(".json"), observation)

    def get_blob(pin, label):
        """Return exact authenticated UTF8 cache bytes; never use a network route."""
        key = pin["git_blob"]
        if key not in cached_blob_entries or label not in cached_blob_entries[key]["labels"]:
            raise RuntimeError("Unlisted checked-in blob input: " + label)
        data = cached_blob_bytes[key]
        require_identity(identity(data), pin, "checked-in cache " + label)
        return data


    def artifact_file(relative):
        path = donor / relative
        resolved = path.resolve(strict=True)
        if not resolved.is_relative_to(donor) or path.is_symlink() or not path.is_file():
            raise RuntimeError("Invalid artifact file: " + relative)
        return path

    def unchanged():
        for path, pin in protected:
            require_identity(file_identity(path), pin, str(path))

    def command(stage, argv, target=False, override=None):
        stage_env = env.copy()
        if override:
            stage_env.update(override)
        wall = M["limits"]["target_wall_seconds"] if target else M["limits"]["setup_wall_seconds"]
        record = {"stage": stage, "command": list(map(str, argv)), "cwd": str(src),
                  "started_at": now(), "wall_limit_seconds": wall,
                  "target_stage": target, "automatic_retries": 0}
        write_json(out / "logs" / (stage + ".started.json"), record)
        log_path = out / "logs" / (stage + ".log")
        started = time.monotonic()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        process = None
        timed_out = False
        def limits():
            cpu = M["limits"]["target_cpu_seconds"]
            resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
            space = M["limits"]["target_address_space_bytes"]
            resource.setrlimit(resource.RLIMIT_AS, (space, space))
        try:
            # Direct file capture preserves partial output during an interruption.
            with log_path.open("wb") as stream:
                process = subprocess.Popen(
                    list(map(str, argv)), cwd=src, env=stage_env,
                    stdout=stream, stderr=subprocess.STDOUT, start_new_session=True,
                    preexec_fn=limits if target else None)
                try:
                    process.wait(timeout=wall)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
            if process.returncode != 0 or timed_out:
                raise RuntimeError("First stage failure: " + stage)
            return log_path.read_bytes()
        except BaseException as error:
            if process is not None and process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
            record["failure"] = type(error).__name__ + ": " + str(error)
            raise
        finally:
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            record.update(returncode=None if process is None else process.returncode,
                          timeout=timed_out, finished_at=now(),
                          elapsed_seconds=time.monotonic() - started,
                          child_user_seconds=after.ru_utime - before.ru_utime,
                          child_system_seconds=after.ru_stime - before.ru_stime,
                          cumulative_child_maxrss_kib=after.ru_maxrss,
                          log=file_identity(log_path) if log_path.exists() else None)
            receipts.append(record)
            write_json(out / "logs" / (stage + ".json"), record)
            if target:
                result["native_stages"].append(record)
            persist()
            print("P196_STAGE_RECEIPT " + json.dumps(record, sort_keys=True), flush=True)
            if log_path.exists() and (target or record.get("failure")):
                print(log_path.read_text(encoding="utf-8", errors="replace"), flush=True)

    def axiom_observations(output, expected, stage):
        text = output.decode("utf-8", errors="replace")
        observed = {}
        entries = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text)
        for name, values in entries:
            if name in observed:
                raise RuntimeError("Duplicate axiom observation in " + stage)
            observed[name] = [x.strip() for x in values.split(",") if x.strip()]
        for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", text):
            if name in observed:
                raise RuntimeError("Duplicate axiom observation in " + stage)
            observed[name] = []
        write_json(out / "logs" / (stage + ".axioms.json"),
                   {"expected": expected, "observed": observed})
        if set(observed) != set(expected) or len(expected) != len(set(expected)):
            raise RuntimeError("Missing or unexpected axiom endpoint in " + stage)
        for values in observed.values():
            if not set(values).issubset(set(M["allowed_axioms"])):
                raise RuntimeError("Unapproved axiom dependency in " + stage)
        if "sorryAx" in text or re.search(r"(^|\n).*error:", text):
            raise RuntimeError("Admitted dependency or error in " + stage)
        return observed

    try:
        raw_cache_index = args.cache_index.read_bytes()
        require_identity(identity(raw_cache_index), M["input_cache"]["index"],
                         "checked-in UTF8 cache index")
        cache_index = json.loads(raw_cache_index.decode("utf-8"))
        required_inputs = [(M["prior_failure"]["repair_record"], "explicit-selected-repair")]
        required_inputs.extend((item["pin"], item["label"])
                               for item in M["setup_failure_403"]["files"])
        for target in M["targets"]:
            leaf = target["module"].split(".")[-1]
            required_inputs.extend(((target["source"], leaf + "-source"),
                                    (target["audit"], leaf + "-audit")))
        expected_cache = {}
        for pin, label in required_inputs:
            key = pin["git_blob"]
            row = expected_cache.setdefault(key, {
                "bytes": pin["bytes"], "git_blob": key, "sha256": pin["sha256"],
                "filename": key + ".utf8", "labels": []})
            require_identity(row, pin, "cache index required input " + label)
            row["labels"].append(label)
        expected_index = {
            "schema": "p196.pinned-utf8-blob-cache.v1",
            "entries": sorted(expected_cache.values(), key=lambda row: row["git_blob"]),
        }
        if cache_index != expected_index or len(expected_cache) != M["input_cache"]["entry_count"]:
            raise RuntimeError("Cache index is not the exact complete pinned input set")
        if args.blob_cache.is_symlink():
            raise RuntimeError("Checked-in cache directory must not be a symlink")
        blob_cache = args.blob_cache.resolve(strict=True)
        if not blob_cache.is_dir():
            raise RuntimeError("Checked-in cache directory is absent")
        expected_names = {row["filename"] for row in cache_index["entries"]}
        if {path.name for path in blob_cache.iterdir()} != expected_names:
            raise RuntimeError("Checked-in cache files differ from the exact index")
        for row in cache_index["entries"]:
            if not re.fullmatch(r"[0-9a-f]{40}\.utf8", row["filename"]):
                raise RuntimeError("Unexpected checked-in cache filename")
            path = blob_cache / row["filename"]
            if path.is_symlink() or not path.is_file() or path.resolve(strict=True).parent != blob_cache:
                raise RuntimeError("Invalid checked-in cache file")
            data = path.read_bytes()
            require_identity(identity(data), row, "checked-in cache " + row["filename"])
            data.decode("utf-8")
            copy = out / "frozen-blob-cache" / row["filename"]
            copy.write_bytes(data)
            require_identity(file_identity(copy), row, "evidence cache copy")
            cached_blob_entries[row["git_blob"]] = row
            cached_blob_bytes[row["git_blob"]] = data
            protected.extend(((path, row), (copy, row)))
        (out / "INPUT_BLOB_CACHE_INDEX.json").write_bytes(raw_cache_index)
        protected.append((args.cache_index.resolve(strict=True), M["input_cache"]["index"]))
        result["input_cache"] = {
            "status": "EXACT_CHECKED_IN_UTF8_INPUTS",
            "index": identity(raw_cache_index),
            "authenticated_files": len(cached_blob_entries),
            "git_blob_api_reads": 0,
        }
        setup_inputs = {}
        for item in M["setup_failure_403"]["files"]:
            if pathlib.Path(item["name"]).name != item["name"]:
                raise RuntimeError("Invalid archived setup evidence filename")
            data = get_blob(item["pin"], item["label"])
            path = out / "prior-setup-failure" / item["name"]
            path.write_bytes(data)
            require_identity(file_identity(path), item["pin"], "archived setup403 evidence")
            setup_inputs[item["name"]] = data
        setup_observations = json.loads(setup_inputs["Observations.json"])
        setup_result = setup_observations["original_result"]
        if (setup_observations["run"] != M["setup_failure_403"]["run_id"] or
                setup_observations["job"] != M["setup_failure_403"]["job_id"] or
                setup_observations["commit"] != M["setup_failure_403"]["source_commit"] or
                setup_observations["status"] != "SETUP_FAILED_BEFORE_ANY_NATIVE_GATE"):
            raise RuntimeError("Archived setup403 provenance differs")
        if (setup_result["native_stages"] or setup_result["modules"] or
                setup_result["failure"]["type"] != "HTTPError" or
                setup_result["failure"]["message"] != "HTTP Error 403: Forbidden"):
            raise RuntimeError("Archived setup403 was not the observed zero-native failure")
        if json.loads(setup_inputs["OriginalStdout.json"]) != setup_result:
            raise RuntimeError("Archived setup403 stdout differs from its exact observation")
        if setup_observations["artifact"]["id"] == M["prior_run"]["artifact"]["id"]:
            raise RuntimeError("Partial setup evidence must not be used as the accepted donor")
        result["archived_setup_failure_403"] = {
            "run_id": setup_observations["run"], "job_id": setup_observations["job"],
            "source_commit": setup_observations["commit"],
            "native_stage_count": 0, "accepted_new_module_count": 0,
            "partial_artifact_is_provider_donor": False,
            "files": M["setup_failure_403"]["files"],
        }
        persist()
        raw_observations = args.observations.read_bytes()
        raw_prior_log = args.prior_log.read_bytes()
        require_identity(identity(raw_observations), M["prior_run"]["observations"], "frozen observations")
        require_identity(identity(raw_prior_log), M["prior_run"]["whole_job_log"], "whole original job log")
        observations = json.loads(raw_observations)
        (out / "prior-run" / "FrozenObservations.json").write_bytes(raw_observations)
        (out / "prior-run" / "OriginalJob.log").write_bytes(raw_prior_log)
        artifact = api_json("GET", "/actions/artifacts/" + str(M["prior_run"]["artifact"]["id"]),
                            "accepted-artifact-metadata")
        expected_artifact = M["prior_run"]["artifact"]
        for field in ("id", "name", "size_in_bytes", "digest", "created_at"):
            if artifact.get(field) != expected_artifact[field]:
                raise RuntimeError("Accepted artifact metadata mismatch: " + field)
        if artifact.get("expired"):
            raise RuntimeError("Accepted artifact has expired")
        for field in ("id", "head_sha", "head_branch"):
            if artifact["workflow_run"].get(field) != expected_artifact["workflow_run"][field]:
                raise RuntimeError("Accepted artifact workflow provenance mismatch")
        write_json(out / "PRIOR_ARTIFACT_OBSERVED.json",
                   {"observed_at": now(), "metadata": artifact})
        for relative in M["original_evidence_files"]:
            data = artifact_file(relative).read_bytes()
            (out / "prior-run" / relative).write_bytes(data)
        prior_result_bytes = artifact_file("RESULT.json").read_bytes()
        require_identity(identity(prior_result_bytes), M["prior_run"]["exact_result_file"],
                         "exact original RESULT.json")
        prior_result = json.loads(prior_result_bytes)
        if prior_result != observations["original_final_result"]:
            raise RuntimeError("Original RESULT differs from the frozen log observation")
        if prior_result["status"] != M["prior_run"]["required_status"]:
            raise RuntimeError("Expected the preserved partial-success/first-failure result")
        if prior_result["source_commit"] != M["prior_run"]["source_commit"]:
            raise RuntimeError("Prior result source commit differs")
        prior_native = prior_result["native_stages"]
        count = M["prior_run"]["successful_prefix_native_stages"]
        if (len(prior_native) != M["prior_run"]["native_stage_count"] or
                count != 6 or len(prior_native) != count + 1):
            raise RuntimeError("Prior stage sequence differs")
        expected_prefix = [
            module.split(".")[-1] + "-" + suffix
            for module in M["prior_run"]["accepted_prefix_modules"]
            for suffix in ("compile", "official-replay", "imported-audit")]
        if [r["stage"] for r in prior_native[:count]] != expected_prefix:
            raise RuntimeError("Prior accepted prefix stage order differs")
        for row in prior_native[:count]:
            if row["returncode"] != 0 or row.get("failure") or row.get("timeout"):
                raise RuntimeError("Prior accepted prefix has an unsuccessful native gate")
        failed = prior_native[count]
        if failed["stage"] != M["prior_failure"]["stage"] or failed["returncode"] != 1:
            raise RuntimeError("Original first failure differs")
        require_identity(failed["log"], M["prior_failure"]["log"], "original failure log receipt")
        if [r["module"] for r in prior_result["modules"]] != M["prior_run"]["accepted_prefix_modules"]:
            raise RuntimeError("Prior accepted modules are not exactly the two-module prefix")
        require_identity(prior_result["durable_manifest"],
                         M["prior_run"]["previous_durable_manifest"], "already exported seven-object custody")
        prior_checker_manifest = json.loads(artifact_file("CHECKER.json").read_bytes())
        if prior_checker_manifest["prior_custody_unchanged"] != prior_result["checker"]:
            raise RuntimeError("Original checker custody differs from its accepted result")
        require_identity(prior_checker_manifest["copied_executable"],
                         M["checker"]["executable"], "prior copied checker receipt")
        if prior_checker_manifest["recompiled"] or prior_checker_manifest["copied_mode"] != "0o755":
            raise RuntimeError("Prior checker copy mode/custody differs")
        prior_stages = json.loads(artifact_file("STAGES.json").read_bytes())
        if prior_stages != observations["original_stage_receipts"]:
            raise RuntimeError("Original stage receipts differ from the full job log")
        if len(prior_stages) != M["prior_run"]["total_stage_count"]:
            raise RuntimeError("Prior stage count differs")
        original_sums = json.loads(artifact_file("SHA256SUMS.json").read_bytes())
        for relative in M["original_evidence_files"]:
            if relative != "SHA256SUMS.json":
                require_identity(file_identity(artifact_file(relative)),
                                 original_sums[relative], "original evidence " + relative)
        original_providers = json.loads(artifact_file("RESTORED_PROVIDERS.json").read_bytes())
        if original_providers != prior_result["accepted_providers"]:
            raise RuntimeError("Original restored-provider receipts differ from the exact final result")
        inherited = [p for p in artifact_providers if p["artifact_acceptance_kind"] == "inherited"]
        if {x["module"] for x in original_providers} != {x["module"] for x in inherited}:
            raise RuntimeError("Prior inherited153-provider set differs")
        prior_new = [p for p in artifact_providers if p["artifact_acceptance_kind"] == "prior_new_module"]
        if {x["module"] for x in prior_result["modules"]} != {x["module"] for x in prior_new}:
            raise RuntimeError("Prior accepted two-module set differs")
        # Preserve the completed legacy110 custody; no old helper is executed.
        legacy_spec = M["legacy_custody"]
        if prior_result["legacy110_raw_restoration"] != legacy_spec["original_receipt"]:
            raise RuntimeError("Original legacy110 receipt differs")
        if prior_result["legacy_restore_preparation"] != legacy_spec["original_preparation"]:
            raise RuntimeError("Original legacy preparation differs")
        legacy_raw = artifact_file(legacy_spec["report"]["artifact_path"]).read_bytes()
        require_identity(identity(legacy_raw), legacy_spec["report"], "original legacy110 raw report")
        require_identity(identity(legacy_raw), original_sums[legacy_spec["report"]["artifact_path"]],
                         "legacy110 report original checksum")
        require_identity(identity(legacy_raw), prior_result["legacy110_raw_restoration"]["report"],
                         "legacy110 report original result receipt")
        legacy_report = json.loads(legacy_raw)
        if (legacy_report["status"] != "PASSED_EXACT_RAW_RESTORATION" or
                legacy_report["counts"] != legacy_spec["expected_counts"] or
                legacy_report["overlaps"] != legacy_spec["expected_overlap"] or
                legacy_report["verified_modern"] != legacy_spec["original_modern_modules"]):
            raise RuntimeError("Original completed legacy110 scope differs")
        for key in ("accepted_provider_compilations", "accepted_provider_replays",
                    "native_invocations", "network_calls", "credential_changes",
                    "new_object_encodings", "publication_writes"):
            if legacy_report[key] != 0:
                raise RuntimeError("Original legacy report has an unexpected operation: " + key)
        if (len(legacy_report["verified_legacy"]) != 110 or
                len(legacy_report["admitted"]) != 109):
            raise RuntimeError("Original legacy110/109 authentication counts differ")
        legacy_by_module = {row["module"]: row for row in legacy_report["verified_legacy"]}
        expected_legacy = set(legacy_spec["exclusive_legacy_modules"]) | set(legacy_spec["expected_overlap"])
        if len(legacy_by_module) != 110 or set(legacy_by_module) != expected_legacy:
            raise RuntimeError("Original verified legacy module set differs")
        provider_by_module = {row["module"]: row for row in M["providers"]}
        for module, row in legacy_by_module.items():
            current = provider_by_module[module]
            if row["imports"] != current["imports"]:
                raise RuntimeError("Inherited legacy import binding differs: " + module)
            for kind in ("source", "object"):
                require_identity(row[kind], current[kind], "inherited legacy " + module + " " + kind)
        admission_pin = legacy_spec["original_admission_result"]
        admission_bytes = artifact_file(admission_pin["artifact_path"]).read_bytes()
        require_identity(identity(admission_bytes), admission_pin,
                         "original legacy admission RESULT")
        require_identity(identity(admission_bytes), original_sums[admission_pin["artifact_path"]],
                         "original legacy admission RESULT checksum")
        admission_result = json.loads(admission_bytes)
        historical_admitted = [row for row in admission_result["accepted_providers"]
                               if row["module"] in set(legacy_spec["exclusive_legacy_modules"])]
        if legacy_report["admitted"] != historical_admitted:
            raise RuntimeError("Original109 full legacy admission receipts differ")
        current_admitted = [row for row in original_providers
                            if row["module"] in set(legacy_spec["exclusive_legacy_modules"])]
        if ([row["module"] for row in historical_admitted] !=
                [row["module"] for row in current_admitted] or len(current_admitted) != 109):
            raise RuntimeError("Current109 legacy restoration scope or order differs")
        for historical, current in zip(historical_admitted, current_admitted):
            module = historical["module"]
            if historical["imports"] != provider_by_module[module]["imports"]:
                raise RuntimeError("Original legacy admission imports differ: " + module)
            for flag in ("recompiled", "replayed"):
                if historical.get(flag) is not False or current.get(flag) is not False:
                    raise RuntimeError("Legacy admission/restoration has an unexpected native action")
            for kind in ("source", "object", "trace", "audit"):
                if (kind in historical) != (kind in current):
                    raise RuntimeError("Legacy admission/restoration identity fields differ")
                if kind in historical:
                    require_identity(current[kind], historical[kind],
                                     "current legacy restoration " + module + " " + kind)
        for item in legacy_spec["files"]:
            path = artifact_file(item["artifact_path"])
            require_identity(file_identity(path), item, "original legacy preparation input")
            require_identity(file_identity(path), original_sums[item["artifact_path"]],
                             "original legacy input checksum")
            dest = out / item["artifact_path"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
            require_identity(file_identity(dest), item, "preserved legacy preparation input")
            protected.append((dest, item))
        legacy_plan = json.loads(artifact_file("legacy-restore/Legacy110Plan.json").read_bytes())
        legacy_subset_raw = legacy_plan["legacy_subset"]["utf8"].encode("utf-8")
        require_identity(identity(legacy_subset_raw), legacy_plan["legacy_subset"]["pin"],
                         "preserved original legacy110 subset")
        legacy_subset = json.loads(legacy_subset_raw)
        materialization_pin = dict(legacy_subset["materialization"])
        materialization_pin["git_blob"] = materialization_pin["blob"]
        require_identity(legacy_report["legacy_materialization"], materialization_pin,
                         "original legacy materialization identity")
        require_identity(legacy_report["modern_result"], legacy_plan["modern_donor"]["result"],
                         "original modern42 donor result identity")
        report_dest = out / legacy_spec["report"]["artifact_path"]
        report_dest.write_bytes(legacy_raw)
        require_identity(file_identity(report_dest), legacy_spec["report"], "preserved legacy110 report")
        protected.append((report_dest, legacy_spec["report"]))
        original_legacy_metadata = artifact_file("LEGACY_ARTIFACT_OBSERVED.json")
        legacy_metadata_dest = out / "LEGACY_ARTIFACT_OBSERVED.json"
        shutil.copyfile(original_legacy_metadata, legacy_metadata_dest)
        require_identity(file_identity(legacy_metadata_dest),
                         original_sums["LEGACY_ARTIFACT_OBSERVED.json"],
                         "preserved original legacy artifact metadata")
        protected.append((legacy_metadata_dest, original_sums["LEGACY_ARTIFACT_OBSERVED.json"]))
        result["legacy110_raw_restoration"] = prior_result["legacy110_raw_restoration"]
        result["legacy_restore_preparation"] = prior_result["legacy_restore_preparation"]
        result["inherited_legacy_raw_custody_unchanged"] = True
        result["current_legacy_helper_executions"] = 0
        result["new_legacy_admissions"] = 0
        persist()

        for root_name in ("logs", "sources", "audits", "historical-receipts", "accepted-carriers", "prior-run",
                          "frozen-blob-cache", "prior-setup-failure", "legacy-restore"):
            for path in sorted((donor / root_name).rglob("*")):
                if path.is_file():
                    relative = str(path.relative_to(donor))
                    checked = artifact_file(relative)
                    if relative not in original_sums:
                        raise RuntimeError("Original evidence lacks a checksum receipt")
                    require_identity(file_identity(checked), original_sums[relative], relative)
                    dest = out / "prior-run" / relative
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(checked, dest)
        for kind in ("original_source", "unchanged_audit", "log"):
            pin = M["prior_failure"][kind]
            require_identity(file_identity(artifact_file(pin["artifact_path"])), pin,
                             "preserved failed target " + kind)
        require_identity(file_identity(artifact_file("DURABLE_OBJECTS.json")),
                         M["prior_run"]["previous_durable_manifest"],
                         "previous seven-object durable manifest")
        repair_bytes = get_blob(M["prior_failure"]["repair_record"], "explicit-selected-repair")
        (out / "SELECTED_REPAIR.json").write_bytes(repair_bytes)
        repair = json.loads(repair_bytes)
        if repair["selected_source"]["git_blob"] != M["targets"][0]["source"]["git_blob"]:
            raise RuntimeError("Selected repair does not bind the first continuation target")
        if repair["original_source"]["git_blob"] != M["prior_failure"]["original_source"]["git_blob"]:
            raise RuntimeError("Selected repair does not preserve the original failed source")
        require_identity(repair["unchanged_audit"], M["targets"][0]["audit"],
                         "unchanged imported audit of scalar repair")
        expected_paths = {x["object"]["artifact_path"] for x in artifact_providers}
        observed_paths = {str(p.relative_to(donor)) for p in
                          (donor / "objects" / "lib" / "lean" / "P196").rglob("*.olean")}
        failed_object = M["prior_failure"]["optional_unaccepted_object_path"]
        if failed_object in expected_paths:
            raise RuntimeError("Failed object must not be an accepted provider")
        if not expected_paths.issubset(observed_paths) or not (observed_paths - expected_paths).issubset({failed_object}):
            raise RuntimeError("Artifact objects differ from the 155 accepted objects and optional failed object")
        quarantine = {"artifact_path": failed_object, "present": failed_object in observed_paths,
                      "imported": False, "accepted": False, "replayed": False}
        if failed_object in observed_paths:
            path = artifact_file(failed_object)
            require_identity(file_identity(path), original_sums[failed_object], "unaccepted failed object evidence")
            dest = out / "prior-run" / "unaccepted" / path.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest)
            quarantine["evidence_identity"] = file_identity(dest)
        write_json(out / "FAILED_OBJECT_QUARANTINE.json", quarantine)
        result["prior_failed_object"] = quarantine
        restored_rows = []
        for provider in artifact_providers:
            row = {"module": provider["module"], "restored_at": now(),
                   "recompiled": False, "replayed": False}
            actual_members = {}
            for kind in ("source", "object", "trace", "audit"):
                if kind not in provider:
                    continue
                pin = provider[kind]
                path = artifact_file(pin["artifact_path"])
                actual = file_identity(path)
                require_identity(actual, pin, provider["module"] + " " + kind)
                require_identity(actual, original_sums[pin["artifact_path"]],
                                 "Original checksum: " + pin["artifact_path"])
                actual_members[kind] = actual
                if kind == "object":
                    dest = lib / pathlib.Path(*provider["module"].split(".")).with_suffix(".olean")
                else:
                    suffix = {"source": ".lean", "trace": ".trace", "audit": ".audit.lean"}[kind]
                    dest = out / "accepted-sources" / (provider["module"] + suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, dest)
                require_identity(file_identity(dest), pin, "restored " + kind)
                if kind == "object":
                    dest.chmod(0o444)
                    protected.append((dest, pin))
                    row["object_path"] = str(dest)
                row[kind] = actual
            observed_imports = re.findall(
                r"^import ([^\n]+)$",
                artifact_file(provider["source"]["artifact_path"]).read_text(encoding="utf-8"),
                re.MULTILINE)
            if observed_imports != provider["imports"]:
                raise RuntimeError("Accepted source import list differs")
            old_rows = original_providers if provider["artifact_acceptance_kind"] == "inherited" else prior_result["modules"]
            old = next(x for x in old_rows if x["module"] == provider["module"])
            for kind, actual in actual_members.items():
                require_identity(actual, old[kind], "accepted receipt " + provider["module"] + " " + kind)
            if provider["artifact_acceptance_kind"] == "prior_new_module":
                if any(old[k] != "PASS" for k in ("compile", "official_replay", "imported_full_audit")):
                    raise RuntimeError("Prior module lacks three successful acceptance gates")
            if "object_trace_key" in provider:
                key = hashlib.sha256(M["toolchain"].encode())
                for kind in ("object", "trace"):
                    with artifact_file(provider[kind]["artifact_path"]).open("rb") as stream:
                        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                            key.update(chunk)
                if key.hexdigest() != provider["object_trace_key"]:
                    raise RuntimeError("Accepted provider toolchain/object/trace key differs")
            restored_rows.append(row)
        write_json(out / "RESTORED_PROVIDERS.json", restored_rows)
        checker_input = artifact_file(M["checker"]["artifact_path"])
        checker_pin = M["checker"]["executable"]
        require_identity(file_identity(checker_input), checker_pin, "accepted checker")
        require_identity(file_identity(checker_input),
                         original_sums[M["checker"]["artifact_path"]], "checker checksum receipt")
        executable = out / "runtime" / "lean4checker"
        shutil.copyfile(checker_input, executable)
        executable.chmod(0o755)
        require_identity(file_identity(executable), checker_pin, "copied executable checker")
        protected.append((executable, checker_pin))
        checker_source = artifact_file(M["checker"]["source_artifact_path"])
        require_identity(file_identity(checker_source), M["checker"]["source_main"],
                         "accepted official checker Main.lean")
        shutil.copyfile(checker_source, out / "runtime" / "Main.lean")
        write_json(out / "CHECKER.json", {
            "prior_custody_unchanged": prior_result["checker"],
            "restored_at": now(), "copied_executable": file_identity(executable),
            "copied_mode": oct(executable.stat().st_mode & 0o777),
            "recompiled": False})
        result["checker"] = prior_result["checker"]
        unchanged()

        # Retain the donor's actual seven-object Git custody without republishing.
        for name in ("DURABLE_OBJECTS.json", "DURABLE_MANIFEST_RECEIPT.json"):
            data = artifact_file(name).read_bytes()
            require_identity(identity(data), original_sums[name], "inherited Git custody " + name)
            path = out / name
            path.write_bytes(data)
            require_identity(file_identity(path), original_sums[name], "copied inherited Git custody")
            protected.append((path, original_sums[name]))
        result["durable_objects"] = prior_result["durable_objects"]
        result["durable_manifest"] = prior_result["durable_manifest"]
        result["inherited_git_custody_unchanged"] = True

        # Preserve the previous eight artifact-only copies and receipts unchanged.
        pending_manifest_path = M["accepted_object_custody"]["manifest_path"]
        pending_receipt_path = M["accepted_object_custody"]["receipt_path"]
        for name in (pending_manifest_path, pending_receipt_path):
            data = artifact_file(name).read_bytes()
            require_identity(identity(data), original_sums[name],
                             "inherited artifact-only metadata " + name)
            path = out / name
            path.write_bytes(data)
            require_identity(file_identity(path), original_sums[name],
                             "copied artifact-only metadata " + name)
            protected.append((path, original_sums[name]))
        pending_bytes = artifact_file(pending_manifest_path).read_bytes()
        require_identity(identity(pending_bytes),
                         M["prior_run"]["previous_artifact_only_manifest"],
                         "inherited artifact-only manifest")
        pending = json.loads(pending_bytes)
        pending_receipt = json.loads(artifact_file(pending_receipt_path).read_bytes())
        if pending_receipt != prior_result["artifact_only_pending_git_manifest"]:
            raise RuntimeError("Prior artifact-only manifest receipt differs")
        if (pending["status"] != "ARTIFACT_ONLY_PENDING_GIT" or
                pending["published_to_git"] is not False or
                pending["copying_recompiled"] or pending["copying_replayed"]):
            raise RuntimeError("Prior artifact-only custody qualification differs")
        if (pending["objects"] != prior_result["artifact_only_pending_git_objects"] or
                pending["objects"] != M["prior_run"]["previous_artifact_only_objects"]):
            raise RuntimeError("Prior eight artifact-only object receipts differ")
        if ([row["module"] for row in pending["objects"]] != M["accepted_object_custody"]["objects"] or
                len(pending["objects"]) != 8 or M["accepted_object_custody"]["new_copy_objects"]):
            raise RuntimeError("Unexpected inherited artifact-only custody scope")
        for row in pending["objects"]:
            receipt = row["object"]
            expected_path = "artifact-only-pending-git/" + row["module"].split(".")[-1] + ".olean"
            if (receipt["artifact_path"] != expected_path or
                    receipt["custody_status"] != "ARTIFACT_ONLY_PENDING_GIT" or
                    receipt["published_to_git"] is not False or
                    "git_blob" in receipt or "computed_git_blob" not in receipt):
                raise RuntimeError("Inherited artifact-only object receipt is misqualified")
            original = artifact_file(expected_path)
            require_identity(file_identity(original), receipt, "original artifact-only raw copy")
            require_identity(file_identity(original), original_sums[expected_path],
                             "original artifact-only checksum")
            dest = out / expected_path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, dest)
            require_identity(file_identity(dest), receipt, "independent restored artifact-only reread")
            dest.chmod(0o444)
            protected.append((dest, receipt))
        result["artifact_only_pending_git_objects"] = prior_result["artifact_only_pending_git_objects"]
        result["artifact_only_pending_git_manifest"] = prior_result["artifact_only_pending_git_manifest"]
        result["inherited_artifact_only_custody_unchanged"] = True
        persist()
        print("P196_INHERITED_ARTIFACT_ONLY_CUSTODY " +
              json.dumps({"objects": len(pending["objects"]), "new_raw_publication_copies": 0,
                          "manifest": pending_receipt}, sort_keys=True), flush=True)
        unchanged()

        if len(restored_rows) != 155:
            raise RuntimeError("Restored accepted closure is incomplete")
        accepted_modules = {p["module"] for p in M["providers"]}
        for provider in M["providers"]:
            if not set(provider["imports"]).issubset(accepted_modules | {"Std"}):
                raise RuntimeError("Accepted provider has an unbound import")
        result["accepted_providers"] = restored_rows
        persist()
        unchanged()

        rows = []
        available = {x["module"] for x in M["providers"]}
        for target in M["targets"]:
            source = get_blob(target["source"], target["module"].split(".")[-1] + "-source")
            audit = get_blob(target["audit"], target["module"].split(".")[-1] + "-audit")
            imports = re.findall(r"^import ([^\n]+)$", source.decode("utf-8"), re.MULTILINE)
            audit_imports = re.findall(r"^import ([^\n]+)$", audit.decode("utf-8"), re.MULTILINE)
            if imports != target["imports"] or not set(imports).issubset(available):
                raise RuntimeError("Target imports leave the authorized preceding closure")
            if audit_imports != target["audit_imports"] or audit_imports != [target["module"]]:
                raise RuntimeError("Imported audit has an unexpected dependency")
            module_path = pathlib.Path(*target["module"].split("."))
            source_path = src / module_path.with_suffix(".lean")
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (out / "sources" / (target["module"] + ".lean")).write_bytes(source)
            audit_path = audits / (target["module"].split(".")[-1] + "Audit.lean")
            audit_path.write_bytes(audit)
            object_path = lib / module_path.with_suffix(".olean")
            object_path.parent.mkdir(parents=True, exist_ok=True)
            if object_path.exists():
                raise RuntimeError("New target object already exists")
            protected.extend([(source_path, target["source"]), (audit_path, target["audit"])])
            rows.append((target, source_path, audit_path, object_path))
            available.add(target["module"])
        write_json(out / "FROZEN_TARGETS.json", M["targets"])

        command("install-pinned-toolchain", ["elan", "toolchain", "install", M["toolchain"]])
        version = command("lean-version", ["lean", "--version"]).decode().strip()
        if version != M["lean_version_exact"]:
            raise RuntimeError("Lean toolchain version/commit differs from the accepted run")
        sysroot = command("lean-prefix", ["lean", "--print-prefix"]).decode().strip()
        if not pathlib.Path(sysroot, "lib", "lean", "Std.olean").is_file():
            raise RuntimeError("Pinned Lean toolchain lacks precompiled Std")
        result["lean_version"] = version
        result["lean_sysroot"] = sysroot
        result["runtime_observed"] = {
            "lean_executable": file_identity(pathlib.Path(sysroot, "bin", "lean")),
            "Std_object": file_identity(pathlib.Path(sysroot, "lib", "lean", "Std.olean")),
            "observed_at": now()}
        for kind in ("lean_executable", "Std_object"):
            require_identity(result["runtime_observed"][kind], M["runtime_pins"][kind],
                             "same accepted runtime " + kind)
        native_env = {"LEAN_PATH": str(lib), "LEAN_SYSROOT": sysroot}
        for target, source_path, audit_path, object_path in rows:
            leaf = target["module"].split(".")[-1]
            unchanged()
            compile_log = command(leaf + "-compile",
                ["lean", "-o", object_path, str(source_path.relative_to(src))],
                target=True, override=native_env)
            if not object_path.is_file():
                raise RuntimeError("Successful compiler returned no object")
            compiled = file_identity(object_path)
            compile_axioms = axiom_observations(
                compile_log, target["axiom_endpoints"], leaf + "-compile")
            unchanged()
            command(leaf + "-official-replay",
                    [executable, "--verbose", target["module"]],
                    target=True, override=native_env)
            require_identity(file_identity(object_path), compiled, "same replayed object")
            unchanged()
            audit_log = command(leaf + "-imported-audit",
                ["lean", audit_path], target=True, override=native_env)
            imported_axioms = axiom_observations(
                audit_log, target["axiom_endpoints"], leaf + "-imported-audit")
            require_identity(file_identity(object_path), compiled, "same imported object")
            unchanged()
            if imported_axioms != compile_axioms:
                raise RuntimeError("Compilation/import axiom observations differ")
            object_path.chmod(0o444)
            protected.append((object_path, compiled))
            row = {"module": target["module"], "source": target["source"],
                   "audit": target["audit"], "object": compiled,
                   "accepted_at": now(), "compile": "PASS", "official_replay": "PASS",
                   "imported_full_audit": "PASS", "observed_axioms": imported_axioms}
            result["modules"].append(row)
            persist()
            print("P196_TARGET_ACCEPTANCE " + json.dumps(row, sort_keys=True), flush=True)
        unchanged()
        result["status"] = "PASS_THREE_INCOMING14_MODULES"
        result["conjecture_status"] = "P196 remains unresolved. The conditional attachments and physical countermodels do not establish a global196 verdict."
    except BaseException as error:
        result["status"] = "FAILED_OR_INTERRUPTED"
        result["failure"] = {"type": type(error).__name__, "message": str(error),
                             "observed_at": now(), "automatic_retry": False}
        persist()
        raise
    finally:
        result["finished_at"] = now()
        persist()
        sums = {}
        for path in sorted(out.rglob("*")):
            if path.is_file() and path != out / "SHA256SUMS.json":
                sums[str(path.relative_to(out))] = file_identity(path)
        write_json(out / "SHA256SUMS.json", sums)
        print("P196_FINAL_RESULT " + json.dumps(result, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
