#!/usr/bin/env python3
"""Fixed original-provider archive metadata capture; zero Lean or provider execution."""
import base64, hashlib, io, json, os, pathlib, re, resource, select, signal, stat, time, zipfile
import urllib.error, urllib.request

CONFIG = json.loads("{\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"scope\":\"first-hit-incoming-head-provider-data01\",\"packet\":\"research/checkpoints/actual196-first-hit-incoming-head-provider-data01\",\"workflow\":\".github/workflows/p196-first-hit-incoming-head-provider-data01.yml\",\"output_root\":\"p196-first-hit-incoming-head-provider-data01\",\"route_pin\":{\"bytes\":134016,\"sha256\":\"0a580689eab2fe171c79ff49e817c1a7813d8d2fbd3ff89f94aaed305914a015\",\"git_blob_sha1\":\"40d8a417ba888608fbb1d24ad53a885a1d74970e\",\"mode\":\"100644\"},\"archives\":{\"eight\":{\"repository\":\"taco-jpg/p196-algorithm\",\"commit\":\"994712f9e5bcc3263016072bfced4e5660d4b88f\",\"path\":\"research/checkpoints/serotine11-entry-refinements-20261224/recovery/hosted_missing_eight_20261224_lean_environment.zip\",\"bytes\":3996077,\"sha256\":\"e76ce53686a18f5458520bba684b6333da5486dfb53ddc9cbeecbe11aa7be79d\",\"git_blob_sha1\":\"8470abbc886f05baad2ebe3e8ddd2edfecf7f433\"},\"r11_objects\":{\"repository\":\"taco-jpg/p196-algorithm\",\"commit\":\"aac9239b7408b7cf26e9f2349c2da48ac94bc526\",\"path\":\"research/checkpoints/serotine11-first-hit/checked_objects_20261224.zip\",\"bytes\":1181005,\"sha256\":\"9ae6ebf0a573ca5fdf854875a43329e364cd67a590dcad2e7ca73dd89c377d05\",\"git_blob_sha1\":\"a40925fba6af9b4e72c16e27f80b3ba26d55e496\"},\"r1_initial\":{\"repository\":\"taco-jpg/p196-algorithm\",\"commit\":\"47acf2bdf443d84f8ba7bb4960ad210441a4765a\",\"path\":\"research/checkpoints/serotine1-nongrowth/verified_objects.zip\",\"bytes\":653531,\"sha256\":\"81fe9067383b18dcffa311dce281210944d08285cd65a0f31d6f34fa522814bb\",\"git_blob_sha1\":\"c4de87bb6d8bc4468ed3a8269aa5b21b8b56acf8\"},\"r1_continuation2\":{\"repository\":\"taco-jpg/p196-algorithm\",\"commit\":\"95f9e022168988a7000d9f2a4f1c32d2cd621673\",\"path\":\"research/checkpoints/serotine1-nongrowth/continuation2_objects.zip\",\"bytes\":87798,\"sha256\":\"b82dafc63266206d6613a75ff9f39db0ac6e83b99b0ddd183e2fc27f5c6eac8b\",\"git_blob_sha1\":\"9088cb85eba8f6bea736dbfc9c691c99b64af4c5\"}},\"requested\":[{\"module\":\"P196.Agent1PeriodicEighteenReturn.RunAncestry\",\"archive_id\":\"eight\",\"recorded_member\":\"objects/P196/Agent1PeriodicEighteenReturn/RunAncestry.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":2222712,\"sha256\":\"172e717a0ebb6af04ff14634b727a95867a9973236606f6b6bdc4ea2ff291cf2\"},\"original_source\":{\"bytes\":17578,\"sha256\":\"d3728fa7a54007de9d698a5810fb4e5275215f438595c6510e2bbaab50eb7781\",\"git_blob_sha1\":\"e962bc91dc4abe707ccd890944ea0ca3c37cf6e4\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/verification/lastgrowth-dependency-recovery/sources/P196/Agent1PeriodicEighteenReturn/RunAncestry.lean.txt\"},\"original_native_authority\":{\"bytes\":19100,\"sha256\":\"f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c\",\"git_blob_sha1\":\"9b17f958c83b08db566925c4c0e9a9f28c79485d\",\"mode\":\"100644\"}},{\"module\":\"P196.Drafts.Agent7RunPopulationRenewal.AncestryExtinction\",\"archive_id\":\"eight\",\"recorded_member\":\"objects/P196/Drafts/Agent7RunPopulationRenewal/AncestryExtinction.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":742080,\"sha256\":\"17b00d849a34335b2541e5db2f14c9e94662337a6d52d3d7bb2dc6ed16b0ccb5\"},\"original_source\":{\"bytes\":9945,\"sha256\":\"15e70b7f0854c6b177d3070d3da49edbac008e652d73edb2911849d30506fe6f\",\"git_blob_sha1\":\"1de203a4645964d8c4d8db48cb295837cb245f98\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/verification/lastgrowth-dependency-recovery/sources/P196/Drafts/Agent7RunPopulationRenewal/AncestryExtinction.lean.txt\"},\"original_native_authority\":{\"bytes\":19100,\"sha256\":\"f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c\",\"git_blob_sha1\":\"9b17f958c83b08db566925c4c0e9a9f28c79485d\",\"mode\":\"100644\"}},{\"module\":\"P196.PaperLowCenters.Step\",\"archive_id\":\"eight\",\"recorded_member\":\"objects/P196/PaperLowCenters/Step.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":934616,\"sha256\":\"9ac94bf64a671f64d1a0f44166d042a216ef28b5f1a1fca94cbf51ba088cca4d\"},\"original_source\":{\"bytes\":5378,\"sha256\":\"cfce0ae4037f852fbe3f94718526661d62af9a45c219247cd29665fd5bb8a5b5\",\"git_blob_sha1\":\"3908fdd6facd58c9ac59d2e2aaa4addaef129a5b\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/verification/lastgrowth-dependency-recovery/sources/P196/PaperLowCenters/Step.lean.txt\"},\"original_native_authority\":{\"bytes\":19100,\"sha256\":\"f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c\",\"git_blob_sha1\":\"9b17f958c83b08db566925c4c0e9a9f28c79485d\",\"mode\":\"100644\"}},{\"module\":\"P196.PaperLowCenters.CentralAncestry\",\"archive_id\":\"eight\",\"recorded_member\":\"objects/P196/PaperLowCenters/CentralAncestry.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":923448,\"sha256\":\"b344bd388b262290b5cbd4580596261a00336db3aa33e97d474b203f624506d1\"},\"original_source\":{\"bytes\":7078,\"sha256\":\"66a39560cc1b070dfccce9b1b0588af67d443985d25d45bf39c627b1beec4063\",\"git_blob_sha1\":\"d1aac84ee2990c86dce170bbdb0cf1fc1c87196d\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/verification/lastgrowth-dependency-recovery/sources/P196/PaperLowCenters/CentralAncestry.lean.txt\"},\"original_native_authority\":{\"bytes\":19100,\"sha256\":\"f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c\",\"git_blob_sha1\":\"9b17f958c83b08db566925c4c0e9a9f28c79485d\",\"mode\":\"100644\"}},{\"module\":\"P196.PaperLowCenters.Recurrence\",\"archive_id\":\"eight\",\"recorded_member\":\"objects/P196/PaperLowCenters/Recurrence.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":310008,\"sha256\":\"9556975016fccd5310fbd432f870db9368232ed84aea2ee2760c47f32f52a0c5\"},\"original_source\":{\"bytes\":5245,\"sha256\":\"382127637148782da3da25fb12a23d562f05c8c7d8a953a32906a0e07edc8458\",\"git_blob_sha1\":\"990a8fb2d1ca82c735031f869394eb152cae7f45\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/verification/lastgrowth-dependency-recovery/sources/P196/PaperLowCenters/Recurrence.lean.txt\"},\"original_native_authority\":{\"bytes\":19100,\"sha256\":\"f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c\",\"git_blob_sha1\":\"9b17f958c83b08db566925c4c0e9a9f28c79485d\",\"mode\":\"100644\"}},{\"module\":\"P196.PaperLowCenters.Quantitative\",\"archive_id\":\"eight\",\"recorded_member\":\"objects/P196/PaperLowCenters/Quantitative.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":1659464,\"sha256\":\"226daa331097a5f3888d4459e7245a4a753253ceb4c314a73a4b14ddec54ade4\"},\"original_source\":{\"bytes\":12589,\"sha256\":\"e3312bf9160fee0ffe5268a35a9de45fd4393ddfd72fb5046f68398df4bb258a\",\"git_blob_sha1\":\"c68f449131f0a6484fbbce0dcb67652d1d8310eb\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/verification/lastgrowth-dependency-recovery/sources/P196/PaperLowCenters/Quantitative.lean.txt\"},\"original_native_authority\":{\"bytes\":19100,\"sha256\":\"f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c\",\"git_blob_sha1\":\"9b17f958c83b08db566925c4c0e9a9f28c79485d\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.LastGrowthWindow\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/LastGrowthWindow.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":663872,\"sha256\":\"605e708d882f23960e13250547d676f9e99f3fa61668c8efc312f4013c2f6c03\"},\"original_source\":{\"bytes\":7996,\"sha256\":\"6d8340ae1303803189674fde087e88a4033c05a8013d70e48c107fbf7d486204\",\"git_blob_sha1\":\"7d9be815dd96bda7a0cb46f01ec69411ca007a05\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/LastGrowthWindow.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.GlobalFrontier\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/GlobalFrontier.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":371952,\"sha256\":\"708d2e35b6bfce9f1f37d03eb764582ff46f3974da9d3557c1b55aaff9b712f3\"},\"original_source\":{\"bytes\":8935,\"sha256\":\"38f5b19db4e5389a63420efbf47f20a59db02ab1aab909b35c86de5aae954933\",\"git_blob_sha1\":\"ed4adfb2c46fa337ae2a98333c2db63eb63d06c8\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/GlobalFrontier.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.Scalar\",\"archive_id\":\"r1_initial\",\"recorded_member\":\"P196/Direct196Nongrowth/Scalar.olean\",\"member_selection\":\"UNIQUE_RECORDED_MODULE_SUFFIX\",\"expected_object\":{\"bytes\":1104368,\"sha256\":\"298ead360748d62d012732f1a92b3c37d531aec0df83ef4f2a330393b20cfb2f\"},\"original_source\":{\"bytes\":2893,\"sha256\":\"b7d1b6d4c2ecd7e5d6b9d4ac57d1843a04691fc4f50fd58e34a63bad3d3f2d0f\",\"git_blob_sha1\":\"2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c\",\"mode\":\"100644\",\"commit\":\"47acf2bdf443d84f8ba7bb4960ad210441a4765a\",\"path\":\"research/checkpoints/serotine1-nongrowth/P196/Direct196Nongrowth/Scalar.lean.txt\"},\"original_native_authority\":{\"bytes\":10547,\"sha256\":\"493015b355154f726f24896386b666581a7441400701f6a10cc3db64028a1210\",\"git_blob_sha1\":\"b74ee352b4cec95ae251c2c1c99b95441d175543\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.Profiles\",\"archive_id\":\"r1_initial\",\"recorded_member\":\"P196/Direct196Nongrowth/Profiles.olean\",\"member_selection\":\"UNIQUE_RECORDED_MODULE_SUFFIX\",\"expected_object\":{\"bytes\":101816,\"sha256\":\"55688a8faa9d431cc4850a48167e214642ffde6d3aa06872451616992a6a1aef\"},\"original_source\":{\"bytes\":3701,\"sha256\":\"5c9d42ea30d9b9b4662ddd11aabc5808f5b8465ba1db2c18d28eae42878d9304\",\"git_blob_sha1\":\"f9daf7ce3824a29fc05cf2717100513d73b22a3e\",\"mode\":\"100644\",\"commit\":\"47acf2bdf443d84f8ba7bb4960ad210441a4765a\",\"path\":\"research/checkpoints/serotine1-nongrowth/P196/Direct196Nongrowth/Profiles.lean.txt\"},\"original_native_authority\":{\"bytes\":10547,\"sha256\":\"493015b355154f726f24896386b666581a7441400701f6a10cc3db64028a1210\",\"git_blob_sha1\":\"b74ee352b4cec95ae251c2c1c99b95441d175543\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.Double\",\"archive_id\":\"r1_initial\",\"recorded_member\":\"P196/Direct196Nongrowth/Double.olean\",\"member_selection\":\"UNIQUE_RECORDED_MODULE_SUFFIX\",\"expected_object\":{\"bytes\":659592,\"sha256\":\"dbb8d8b824abd95dea3ed927db964dc9ffac355ef1ebaed380f2184dd9003a43\"},\"original_source\":{\"bytes\":1556,\"sha256\":\"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd\",\"git_blob_sha1\":\"a10df83304707039c299ff7737d31a057e5f1749\",\"mode\":\"100644\",\"commit\":\"47acf2bdf443d84f8ba7bb4960ad210441a4765a\",\"path\":\"research/checkpoints/serotine1-nongrowth/P196/Direct196Nongrowth/Double.lean.txt\"},\"original_native_authority\":{\"bytes\":10547,\"sha256\":\"493015b355154f726f24896386b666581a7441400701f6a10cc3db64028a1210\",\"git_blob_sha1\":\"b74ee352b4cec95ae251c2c1c99b95441d175543\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.DoubleProfiles\",\"archive_id\":\"r1_initial\",\"recorded_member\":\"P196/Direct196Nongrowth/DoubleProfiles.olean\",\"member_selection\":\"UNIQUE_RECORDED_MODULE_SUFFIX\",\"expected_object\":{\"bytes\":83904,\"sha256\":\"c848d36d3f1986016a46e14c42fa63c0a2ab597c5631d1ecb1553e2866a1de0c\"},\"original_source\":{\"bytes\":2422,\"sha256\":\"72ae2e7bb2a6491aa3eb7faacf80aabbc4e2089a2acbf24498c6b9f78c70a5ca\",\"git_blob_sha1\":\"accf96a46f17d80fb113dfd74508d932923a4f96\",\"mode\":\"100644\",\"commit\":\"47acf2bdf443d84f8ba7bb4960ad210441a4765a\",\"path\":\"research/checkpoints/serotine1-nongrowth/P196/Direct196Nongrowth/DoubleProfiles.lean.txt\"},\"original_native_authority\":{\"bytes\":10547,\"sha256\":\"493015b355154f726f24896386b666581a7441400701f6a10cc3db64028a1210\",\"git_blob_sha1\":\"b74ee352b4cec95ae251c2c1c99b95441d175543\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.Actual\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/Actual.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":90104,\"sha256\":\"a1910825f66dd5d64283ec9669558c8e909d8d091992982689a953d78eb7cdf3\"},\"original_source\":{\"bytes\":5790,\"sha256\":\"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69\",\"git_blob_sha1\":\"f22fe956ff1c49f4722807ddcdb9cbf693225bbd\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/Actual.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.ProfiledFrontier\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/ProfiledFrontier.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":296992,\"sha256\":\"18d917c420714b8ee0201dadd6ec4159294a00d57242d95ec130de24aecb900f\"},\"original_source\":{\"bytes\":7816,\"sha256\":\"aa03a99b7e45e7118f2833da84d28e1e51131da48b5c063caff7fc91e8cda259\",\"git_blob_sha1\":\"89eb26fecc9c71df48e497f8afebc68a1618f818\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/ProfiledFrontier.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.ActualTwo\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/ActualTwo.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":95272,\"sha256\":\"a72a54033840217067c7158d3a6e6caecabc62823be2d95ee07dfabad1d71540\"},\"original_source\":{\"bytes\":2423,\"sha256\":\"5436eeb6fc7f656e75de1e42372237c5bbb4af343070389b363f69c32508e7e5\",\"git_blob_sha1\":\"dc2563d45cc0db18761025adc9c0846904f7533c\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/ActualTwo.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.Triple\",\"archive_id\":\"r1_continuation2\",\"recorded_member\":\"P196/Direct196Nongrowth/Triple.olean\",\"member_selection\":\"UNIQUE_RECORDED_MODULE_SUFFIX\",\"expected_object\":{\"bytes\":179520,\"sha256\":\"697eed3668cb4506911d51504f579d030959f370e91ef4f45b9d22082bea1705\"},\"original_source\":{\"bytes\":2699,\"sha256\":\"645e3083b528e40b10d591c3380c97842be105b0f6dfc545d8a1111ffa8208e4\",\"git_blob_sha1\":\"34773f12a6445a6dbca4e32ff34e6289a29ef374\",\"mode\":\"100644\",\"commit\":\"95f9e022168988a7000d9f2a4f1c32d2cd621673\",\"path\":\"research/checkpoints/serotine1-nongrowth/P196/Direct196Nongrowth/Triple.lean.txt\"},\"original_native_authority\":{\"bytes\":1697,\"sha256\":\"10b94eaa3aa8ff347bb1b995659ea121182e0c8ea4cb1c09ccf0faf6b2e8700c\",\"git_blob_sha1\":\"e34bb8641527ce1f2eea994d8c52182f79655766\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.TripleProfiles\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/TripleProfiles.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":99408,\"sha256\":\"4ebd6d30cd23d02fc53768fdf811c00fb9fa3c726e3c690355c6a4856c671dba\"},\"original_source\":{\"bytes\":3583,\"sha256\":\"52ab16942165a7018f5ee518aa9735e1bb6b770cd42c6e9652d054a532e14c31\",\"git_blob_sha1\":\"90a6e21e54e6f9b26c8bad1bedf72126bef00660\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/TripleProfiles.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.ActualFour\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/ActualFour.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":73032,\"sha256\":\"570e2a7df2f9c602478ac93f8520b1e6900a934c3b1b70c02546d25c5b1a87fe\"},\"original_source\":{\"bytes\":4668,\"sha256\":\"70cc14413a2f3ef7e512f6ff32e7befb3ba053b093ff609a2f27880d0955d654\",\"git_blob_sha1\":\"ce9cf915a75e816df6c53d6f1b162cf02d1fa8fb\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/ActualFour.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.FullProfiledFrontier\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/FullProfiledFrontier.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":302312,\"sha256\":\"7395463dc52bbac65d64a1fdc5f23f8152f193bcdeda4c090a07a13f4bdc8c07\"},\"original_source\":{\"bytes\":6410,\"sha256\":\"4cd48def7a9bfd0729280b83f943d33dddbfe75f5c15e7d626efe8d69f1747d0\",\"git_blob_sha1\":\"3a2a6b8b7cb60ae8e0d67324c0642404c1b7a595\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/FullProfiledFrontier.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}},{\"module\":\"P196.Direct196Nongrowth.FourEntry\",\"archive_id\":\"r11_objects\",\"recorded_member\":\"P196/Direct196Nongrowth/FourEntry.olean\",\"member_selection\":\"EXACT_RECORDED_MEMBER\",\"expected_object\":{\"bytes\":412600,\"sha256\":\"f26659350aa439f6f7bbc562b73ce4750d73b238a5e1af3e178685727bb95bfd\"},\"original_source\":{\"bytes\":2889,\"sha256\":\"636ae2303e3628138d9b34ad50ff1ced55fa32fb8c91c54d860a85884fa9e461\",\"git_blob_sha1\":\"d7b1ee753b4a12cf5e57155494f9fbae0475ff82\",\"mode\":\"100644\",\"commit\":\"20616aaaef99887c8d3f432e6efb1f6b9c88b7f6\",\"path\":\"research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/FourEntry.lean.txt\"},\"original_native_authority\":{\"bytes\":47766,\"sha256\":\"1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004\",\"git_blob_sha1\":\"1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6\",\"mode\":\"100644\"}}],\"totals\":{\"archives\":4,\"archive_bytes\":5918411,\"objects\":20,\"selected_object_bytes\":11327072},\"limits\":{\"wall_seconds\":210,\"cpu_seconds\":60,\"address_space_bytes\":536870912,\"max_file_bytes\":16777216,\"max_archive_entries\":1024,\"max_member_bytes\":67108864,\"max_declared_uncompressed_bytes_per_archive\":268435456,\"max_document_bytes\":2097152,\"max_stdout_bytes\":4194304,\"max_line_bytes\":65536,\"raw_chunk_bytes\":32768}}")

REPO = CONFIG["repository"]
BRANCH = CONFIG["branch"]
PACKET = CONFIG["packet"]
WORKFLOW_PATH = CONFIG["workflow"]
SCOPE = CONFIG["scope"]
ACTIVATION_PATH = PACKET + "/ACT_REPAIR01.json"
API = "https://api.github.com/repos/" + REPO
TOKEN = os.environ.get("P196_DATA_TOKEN", "")
ARCHIVES = CONFIG["archives"]
REQUESTED = CONFIG["requested"]
LIMITS = CONFIG["limits"]
PREFIX = b"P196_ORIGINAL_PROVIDER_METADATA_V1 "
MAX_RECORD = LIMITS["max_line_bytes"]
MAX_WIRE = LIMITS["max_stdout_bytes"]
CHUNK = LIMITS["raw_chunk_bytes"]
START_NS = BOOTSTRAP_START_NS
DEADLINE_NS = START_NS + LIMITS["wall_seconds"] * 10**9
ROOT = pathlib.Path(OUTPUT_ROOT)
HTTP_OBSERVATIONS = []
OUTPUT_NAMES = {"CAPTURE.json", "INVENTORY.json", "CAPTURE_STATUS.json",
                "DATA_CAPTURE.py", "WORKFLOW.yml", "ACTIVATION.json", "CURRENT_DATA_REVIEW.json"}
OUTPUT_NAMES.update("original-" + key + ".zip" for key in ARCHIVES)

class RecoveryError(RuntimeError):
    pass

def require(ok, label):
    if not ok:
        raise RecoveryError(label)

def remaining():
    left = (DEADLINE_NS - time.monotonic_ns()) / 10**9
    require(left > 0, "CUMULATIVE_DATA_DEADLINE")
    owner = ACTIVATION.get("owner_authorization")
    require(isinstance(owner, dict) and type(owner.get("expires_at_ms")) is int and
            time.time_ns() // 1000000 < owner["expires_at_ms"], "CURRENT_DATA_AUTHORITY_DEADLINE")
    return left

def interrupted(_signum, _frame):
    raise RecoveryError("CUMULATIVE_DATA_DEADLINE")

def digest(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(
                b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def exact_write(name, raw):
    require(name in OUTPUT_NAMES and len(raw) <= LIMITS["max_file_bytes"], "FIXED_BOUNDED_OUTPUT")
    path = ROOT / name
    with path.open("xb") as stream:
        os.chmod(path, 0o600)
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=True, allow_nan=False,
                       sort_keys=True, indent=2) + "\n").encode("ascii")

def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "JSON_DUPLICATE_KEY")
        result[key] = value
    return result

def reject_constant(_value):
    raise RecoveryError("JSON_NONFINITE_NUMBER")

def strict_json(raw):
    return json.loads(raw.decode("utf-8", errors="strict"),
                      object_pairs_hook=unique, parse_constant=reject_constant)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

HTTP = urllib.request.build_opener(NoRedirect())

def read_response(response, limit):
    require(response.status == 200, "HTTP_STATUS")
    require(response.headers.get("Content-Encoding") in (None, "", "identity"),
            "NO_HTTP_CONTENT_TRANSFORM")
    raw = bytearray()
    while True:
        remaining()
        part = response.read(min(65536, limit + 1 - len(raw)))
        if not part:
            break
        raw.extend(part)
        require(len(raw) <= limit, "HTTP_BODY_BOUND")
    return bytes(raw)


def authority_json(path, allow_absent=False):
    head = os.environ["GITHUB_SHA"]
    prep = ACTIVATION["approved_preparation_commit"]
    commit_path = "/commits/" + head + "?per_page=100&page=1"
    prior_path = "/contents/" + ACTIVATION_PATH + "?ref=" + prep
    require(path in (commit_path, prior_path) and
            (not allow_absent or path == prior_path), "FIXED_AUTHORITY_API_PATH")
    phase = "current_commit" if path == commit_path else "prepared_activation_path"
    for attempt in range(1, 4):
        try:
            request = urllib.request.Request(API + path, headers={
                "User-Agent": "p196-fixed-original-provider-metadata",
                "Accept": "application/vnd.github+json", "Accept-Encoding": "identity",
                "Authorization": "Bearer " + TOKEN, "X-GitHub-Api-Version": "2022-11-28"})
            with HTTP.open(request, timeout=min(30, remaining())) as response:
                require(not response.headers.get("Link"), "UNPAGINATED_AUTHORITY_RESPONSE")
                raw = read_response(response, 1024 * 1024)
            value = strict_json(raw)
            require(isinstance(value, dict), "AUTHORITY_JSON_OBJECT")
            HTTP_OBSERVATIONS.append({"authority_phase": phase, "attempt": attempt,
                                      "http_status": 200, "bytes": len(raw),
                                      "sha256": digest(raw)["sha256"]})
            return value
        except urllib.error.HTTPError as error:
            code = error.code
            observation = {"authority_phase": phase, "attempt": attempt, "http_status": code}
            retry_after = error.headers.get("Retry-After") if error.headers else None
            if isinstance(retry_after, str) and re.fullmatch(r"[0-9]{1,6}", retry_after):
                observation["retry_after_seconds"] = int(retry_after)
            HTTP_OBSERVATIONS.append(observation)
            error.close()
            if code == 404 and allow_absent:
                return None
            if code not in (429, 502, 503, 504) or attempt == 3:
                raise RecoveryError("FIXED_AUTHORITY_HTTP_FAILURE") from None
            delay = max(2**attempt, observation.get("retry_after_seconds", 0))
            require(delay < remaining(), "BOUNDED_AUTHORITY_RETRY")
            time.sleep(delay)
    raise RecoveryError("FIXED_AUTHORITY_NOT_RETURNED")

def archive_bytes(key):
    require(key in ARCHIVES, "FIXED_ARCHIVE_KEY")
    spec = ARCHIVES[key]
    require(spec["repository"] == REPO and re.fullmatch(r"[0-9a-f]{40}", spec["commit"]),
            "FIXED_REPOSITORY_COMMIT")
    path = spec["path"]
    require(re.fullmatch(r"[A-Za-z0-9_./-]+", path) and
            ".." not in pathlib.PurePosixPath(path).parts and not path.startswith("/"),
            "FIXED_REPOSITORY_PATH")
    url = "https://raw.githubusercontent.com/" + REPO + "/" + spec["commit"] + "/" + path
    for attempt in range(1, 4):
        before = time.monotonic_ns()
        try:
            request = urllib.request.Request(url, headers={
                "User-Agent": "p196-fixed-original-provider-metadata",
                "Accept-Encoding": "identity"})
            with HTTP.open(request, timeout=min(30, remaining())) as response:
                raw = read_response(response, spec["bytes"])
            require(digest(raw) == {name: spec[name] for name in ("bytes", "sha256", "git_blob_sha1")},
                    "ORIGINAL_ARCHIVE_TRIPLE_BINDING")
            HTTP_OBSERVATIONS.append({"archive_id": key, "attempt": attempt, "http_status": 200,
                                      "bytes": len(raw), "elapsed_ns": time.monotonic_ns() - before})
            return raw
        except urllib.error.HTTPError as error:
            observation = {"archive_id": key, "attempt": attempt, "http_status": error.code}
            retry_after = error.headers.get("Retry-After") if error.headers else None
            if isinstance(retry_after, str) and re.fullmatch(r"[0-9]{1,6}", retry_after):
                observation["retry_after_seconds"] = int(retry_after)
            HTTP_OBSERVATIONS.append(observation)
            code = error.code
            error.close()
            if code not in (429, 502, 503, 504) or attempt == 3:
                raise RecoveryError("FIXED_ARCHIVE_HTTP_FAILURE") from None
            delay = max(2**attempt, observation.get("retry_after_seconds", 0))
            require(delay < remaining(), "BOUNDED_ARCHIVE_RETRY")
            time.sleep(delay)
    raise RecoveryError("FIXED_ARCHIVE_NOT_RETURNED")

def zip_name(item):
    name = item.filename
    directory = item.is_dir()
    normalized = name[:-1] if directory else name
    path = pathlib.PurePosixPath(normalized)
    require(isinstance(name, str) and name == item.orig_filename and
            0 < len(name) <= 512 and re.fullmatch(r"[A-Za-z0-9_./-]+", name) and
            normalized == str(path) and not path.is_absolute() and
            ".." not in path.parts and normalized not in ("", "."), "ZIP_CANONICAL_PATH")
    return name, normalized, directory

def inspect_archive(key, raw):
    selected = [row for row in REQUESTED if row["archive_id"] == key]
    require(bool(selected), "NO_UNSELECTED_ARCHIVE")
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        infos = archive.infolist()
        require(1 <= len(infos) <= LIMITS["max_archive_entries"], "ZIP_ENTRY_BOUND")
        seen, inventory, total, by_name = set(), [], 0, {}
        for item in infos:
            remaining()
            name, normalized, directory = zip_name(item)
            require(normalized not in seen, "ZIP_DUPLICATE_PATH")
            seen.add(normalized)
            require(not (item.flag_bits & (1 | 64)) and
                    item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "ZIP_ENCRYPTION_COMPRESSION")
            require(0 <= item.header_offset < len(raw) and
                    0 <= item.compress_size <= len(raw) and
                    0 <= item.file_size <= LIMITS["max_member_bytes"], "ZIP_MEMBER_HEADER_BOUND")
            total += item.file_size
            require(total <= LIMITS["max_declared_uncompressed_bytes_per_archive"],
                    "ZIP_DECLARED_TOTAL_BOUND")
            unix_word = item.external_attr >> 16
            kind = stat.S_IFMT(unix_word) if item.create_system == 3 else 0
            if directory:
                require(item.file_size == 0 and kind in (0, stat.S_IFDIR), "ZIP_DIRECTORY")
            else:
                require(kind in (0, stat.S_IFREG), "ZIP_REGULAR_FILE_ONLY")
                by_name[name] = item
            inventory.append({
                "member": name, "directory": directory, "bytes": item.file_size,
                "compressed_bytes": item.compress_size, "compression": item.compress_type,
                "crc32": format(item.CRC, "08x"), "header_offset": item.header_offset,
                "flag_bits": item.flag_bits, "create_system": item.create_system,
                "external_attr": item.external_attr, "external_attr_upper_word": unix_word,
                "posix_mode_if_unix": unix_word if item.create_system == 3 else None})
        output = []
        used = set()
        for row in selected:
            remaining()
            recorded = row["recorded_member"]
            require(re.fullmatch(r"[A-Za-z0-9_./-]+", recorded) and recorded.endswith(".olean") and
                    (recorded == row["module"].replace(".", "/") + ".olean" or
                     (key == "eight" and recorded == "objects/" + row["module"].replace(".", "/") + ".olean")),
                    "FIXED_RECORDED_MODULE_MEMBER")
            if row["member_selection"] == "EXACT_RECORDED_MEMBER":
                matches = [name for name in by_name if name == recorded]
            else:
                require(row["member_selection"] == "UNIQUE_RECORDED_MODULE_SUFFIX" and
                        key in ("r1_initial", "r1_continuation2"), "FIXED_MEMBER_SELECTION_RULE")
                matches = [name for name in by_name
                           if name == recorded or name.endswith("/" + recorded)]
            require(len(matches) == 1, "UNIQUE_SELECTED_MODULE_MEMBER")
            name = matches[0]
            require(name not in used, "SELECTED_MEMBER_NOT_REUSED")
            used.add(name)
            item = by_name[name]
            expected = row["expected_object"]
            require(item.file_size == expected["bytes"], "ACCEPTED_OBJECT_HEADER_SIZE")
            data = bytearray()
            with archive.open(item, "r") as stream:
                while True:
                    remaining()
                    part = stream.read(min(65536, expected["bytes"] + 1 - len(data)))
                    if not part:
                        break
                    data.extend(part)
                    require(len(data) <= expected["bytes"], "ACCEPTED_OBJECT_STREAM_BOUND")
            body = bytes(data)
            raw_pin = digest(body)
            require(raw_pin["bytes"] == expected["bytes"] and raw_pin["sha256"] == expected["sha256"],
                    "ACCEPTED_OBJECT_ORIGINAL_BINDING")
            mode = item.external_attr >> 16
            output.append({
                "module": row["module"], "archive_id": key,
                "original_recorded_member": recorded, "exact_member": name,
                "member_selection_rule": row["member_selection"], "candidate_count": len(matches),
                "accepted_expected_object": expected, "raw_pin": raw_pin,
                "original_source": row["original_source"],
                "original_native_authority": row["original_native_authority"],
                "zip_metadata_observation": {
                    "create_system": item.create_system, "external_attr": item.external_attr,
                    "external_attr_upper_word": mode,
                    "posix_mode_if_unix": mode if item.create_system == 3 else None,
                    "permission_bits_if_unix": stat.S_IMODE(mode) if item.create_system == 3 else None,
                    "flag_bits": item.flag_bits, "compression": item.compress_type,
                    "compressed_bytes": item.compress_size, "crc32": format(item.CRC, "08x")},
                "original_native_filesystem_mode": "UNRECORDED_NOT_INFERRED_FROM_ZIP",
                "current_restoration_permissions": 420,
                "current_restoration_mode_basis": "EXPLICIT_CURRENT_DESTINATION_CHOICE_0644",
                "binding_match": True, "provider_compile": 0, "provider_replay": 0,
                "mathematical_credit": 0})
            del body, data
    return output, {"archive_id": key, "pin": digest(raw),
                    "entry_count": len(inventory), "declared_uncompressed_bytes": total,
                    "selected_count": len(output), "entries": inventory}

def validate_current():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_REPOSITORY_ID") == "1417407400" and
            os.environ.get("GITHUB_REF_NAME") == BRANCH and
            os.environ.get("GITHUB_REF") == "refs/heads/main" and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
            os.environ.get("GITHUB_JOB") == "capture", "CURRENT_MAIN_SINGLE_DATA_ATTEMPT")
    head = os.environ.get("GITHUB_SHA", "")
    require(re.fullmatch(r"[0-9a-f]{40}", head) and
            os.environ.get("GITHUB_WORKFLOW_SHA") == head and
            os.environ.get("GITHUB_WORKFLOW_REF") == REPO + "/" + WORKFLOW_PATH + "@refs/heads/main",
            "ACTUAL_EXECUTING_WORKFLOW")
    require(os.environ.get("GITHUB_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_ACTOR_ID") == "128518157" and
            os.environ.get("GITHUB_TRIGGERING_ACTOR") == "sodium-qed", "AUTHENTICATED_DATA_PUBLISHER")
    require(isinstance(TOKEN, str) and 16 <= len(TOKEN) <= 4096, "MASKED_READ_ONLY_AUTHORITY_TOKEN")
    require(ACTIVATION["schema"] == "p196-fixed-original-provider-data-activation-v1" and
            ACTIVATION["enabled"] is True and
            ACTIVATION["status"] == "ROOT_APPROVED_FIXED_ORIGINAL_PROVIDER_METADATA_DATA" and
            ACTIVATION["scope"] == SCOPE and ACTIVATION["fixed_config"] == CONFIG and
            ACTIVATION["native_runs"] == 0 and ACTIVATION["provider_runs"] == 0 and
            ACTIVATION["git_writes"] == 0 and ACTIVATION["component_admission"] is False,
            "EXACT_DATA_SCOPE_AND_NO_NATIVE")
    require("task" not in ACTIVATION and "approved_task_id" not in ACTIVATION,
            "NO_SUBSTITUTED_TASK_IDENTITY")
    owner = ACTIVATION["owner_authorization"]
    require(owner["kind"] == "AUTHENTICATED_GITHUB_WRITER_FIXED_READ_ONLY_DATA" and
            owner["writer"] == {"login": "sodium-qed", "id": 128518157},
            "EXPLICIT_CURRENT_DATA_OWNER")
    now = time.time_ns() // 1000000
    require(type(owner["issued_at_ms"]) is int and type(owner["expires_at_ms"]) is int and
            owner["issued_at_ms"] <= now + 60000 and
            210000 <= owner["expires_at_ms"] - owner["issued_at_ms"] <= 3600000 and
            now + 210000 < owner["expires_at_ms"], "BOUNDED_CURRENT_DATA_AUTHORITY")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}", ACTIVATION["activation_id"]) and
            re.fullmatch(r"[0-9a-f]{40}", ACTIVATION["approved_preparation_commit"]),
            "FRESH_DATA_ACTIVATION_BINDING")
    event_path = pathlib.Path(os.environ["GITHUB_EVENT_PATH"])
    require(event_path.is_file() and event_path.stat().st_size <= 8 * 1024**2,
            "BOUNDED_ACTUAL_PUSH_EVENT")
    event = strict_json(event_path.read_bytes())
    require(event["ref"] == "refs/heads/main" and
            event["before"] == ACTIVATION["approved_preparation_commit"] and
            event["after"] == head and event["forced"] is False and
            event["created"] is False and event["deleted"] is False and
            event["repository"]["full_name"] == REPO and event["repository"]["id"] == 1417407400 and
            event["sender"]["login"] == "sodium-qed" and event["sender"]["id"] == 128518157,
            "ACTUAL_REVIEWED_DATA_PUSH")
    require(len(event["commits"]) == 1 and event["commits"][0]["id"] == head and
            event["head_commit"]["id"] == head, "SINGLE_DATA_ACTIVATION_COMMIT")
    commit = authority_json("/commits/" + head + "?per_page=100&page=1")
    parents = commit.get("parents")
    require(commit.get("sha") == head and isinstance(parents, list) and len(parents) == 1 and
            parents[0].get("sha") == ACTIVATION["approved_preparation_commit"],
            "ACTUAL_SINGLE_PARENT_REVIEWED_PREPARATION")
    files = commit.get("files")
    require(isinstance(files, list) and len(files) == 1 and
            files[0].get("filename") == ACTIVATION_PATH and
            files[0].get("status") in ("added", "modified") and
            "previous_filename" not in files[0] and
            files[0].get("sha") == digest(ACTIVATION_SOURCE)["git_blob_sha1"],
            "ONLY_REVIEWED_DATA_ACTIVATION_CHANGED")
    prior = authority_json("/contents/" + ACTIVATION_PATH + "?ref=" +
                           ACTIVATION["approved_preparation_commit"], allow_absent=True)
    if files[0]["status"] == "added":
        require(prior is None, "ADDED_ACTIVATION_WAS_ABSENT")
    else:
        require(isinstance(prior, dict) and prior.get("type") == "file" and
                prior.get("path") == ACTIVATION_PATH and
                re.fullmatch(r"[0-9a-f]{40}", prior.get("sha", "")),
                "MODIFIED_ACTIVATION_EXISTED_AT_PREPARATION")
    require(ACTIVATION["approved_controller"] == digest(WORKER_SOURCE) and
            ACTIVATION["approved_workflow"] == digest(WORKFLOW_SOURCE) and
            ACTIVATION["current_data_review"] == digest(REVIEW_SOURCE), "CURRENT_REVIEW_AND_CODE_BINDINGS")
    require(ACTIVATION["output_contract"] == "twenty_exact_object_metadata_four_original_archives" and
            ROOT.is_dir() and not ROOT.is_symlink() and ROOT.name == CONFIG["output_root"],
            "FIXED_DATA_OUTPUT_CONTRACT")
    remaining()

def make_lines(documents, manifest):
    bundle_id = digest(manifest)["sha256"]
    records = [{"kind": "META", "scope": SCOPE, "bundle_id": bundle_id,
                "archives": list(ARCHIVES), "documents": [
                    {"path": name, **digest(raw), "parts": (len(raw) + CHUNK - 1) // CHUNK}
                    for name, raw in documents]}]
    for name, raw in documents:
        for index, offset in enumerate(range(0, len(raw), CHUNK)):
            chunk = raw[offset:offset + CHUNK]
            records.append({"kind": "PART", "scope": SCOPE, "bundle_id": bundle_id,
                            "path": name, "index": index, "offset": offset, **digest(chunk),
                            "base64": base64.b64encode(chunk).decode("ascii")})
    records.append({"kind": "DONE", "scope": SCOPE, "bundle_id": bundle_id,
                    "document_count": len(documents), "prior_records": len(records),
                    "native_calls": 0, "provider_calls": 0, "git_writes": 0,
                    "component_admission": False})
    lines = [PREFIX + json.dumps(record, ensure_ascii=True, allow_nan=False, sort_keys=True,
                                  separators=(",", ":")).encode("ascii") + b"\n" for record in records]
    require(all(len(line) <= MAX_RECORD for line in lines) and
            sum(len(line) for line in lines) + 16384 <= MAX_WIRE, "COMPLETE_STDOUT_WIRE_BOUND")
    return lines, bundle_id

def emit_lines(lines):
    old = os.get_blocking(1)
    try:
        os.set_blocking(1, False)
        for line in lines:
            view = memoryview(line)
            while view:
                _read, ready, _error = select.select([], [1], [], min(1.0, remaining()))
                if not ready:
                    continue
                try:
                    count = os.write(1, view)
                except BlockingIOError:
                    continue
                require(count > 0, "STDOUT_CLOSED")
                view = view[count:]
    finally:
        os.set_blocking(1, old)


def emit_final_status(raw):
    # Attempt the complete saved status without blocking or enlarging the wire budget.
    if len(raw) > 8192:
        return False
    record = {"kind": "STATUS", "scope": SCOPE, "path": "CAPTURE_STATUS.json",
              **digest(raw), "base64": base64.b64encode(raw).decode("ascii")}
    line = b"P196_ORIGINAL_PROVIDER_STATUS_V1 " + json.dumps(
        record, ensure_ascii=True, allow_nan=False, sort_keys=True,
        separators=(",", ":")).encode("ascii") + b"\n"
    if len(line) > 16384:
        return False
    old = None
    try:
        old = os.get_blocking(1)
        os.set_blocking(1, False)
        view = memoryview(line)
        for _ in range(64):
            if not view:
                return True
            _read, ready, _error = select.select([], [1], [], 0)
            if not ready:
                return False
            try:
                count = os.write(1, view)
            except BlockingIOError:
                return False
            if count <= 0:
                return False
            view = view[count:]
        return not view
    except OSError:
        return False
    finally:
        if old is not None:
            try:
                os.set_blocking(1, old)
            except OSError:
                pass

def main():
    signal.signal(signal.SIGALRM, interrupted)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, (DEADLINE_NS - time.monotonic_ns()) / 10**9))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"], LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (LIMITS["max_file_bytes"], LIMITS["max_file_bytes"]))
    status = {"schema": "p196-original-provider-data-status-v1", "scope": SCOPE,
              "status": "STARTED_DATA_ONLY", "native_calls": 0, "provider_calls": 0,
              "git_writes": 0, "component_admission": False, "archives_completed": 0,
              "objects_bound": 0}
    try:
        validate_current()
        for name, raw in (("DATA_CAPTURE.py", WORKER_SOURCE), ("WORKFLOW.yml", WORKFLOW_SOURCE),
                          ("ACTIVATION.json", json_bytes(ACTIVATION)),
                          ("CURRENT_DATA_REVIEW.json", REVIEW_SOURCE)):
            exact_write(name, raw)
        rows, inventories = [], []
        for key in ARCHIVES:
            remaining()
            raw = archive_bytes(key)
            exact_write("original-" + key + ".zip", raw)
            selected, inventory = inspect_archive(key, raw)
            rows.extend(selected)
            inventories.append(inventory)
            status["archives_completed"] += 1
            status["objects_bound"] += len(selected)
            del raw
        require(len(rows) == 20 and len({row["module"] for row in rows}) == 20 and
                {row["module"] for row in rows} == {row["module"] for row in REQUESTED} and
                sum(row["raw_pin"]["bytes"] for row in rows) == CONFIG["totals"]["selected_object_bytes"],
                "COMPLETE_FIXED_TWENTY_OBJECT_UNION")
        order = {row["module"]: index for index, row in enumerate(REQUESTED)}
        rows.sort(key=lambda row: order[row["module"]])
        capture = {
            "schema": "p196-fixed-original-provider-transport-capture-v1",
            "status": "PASS_EXACT_ACCEPTED_BYTE_TRANSPORT_METADATA_ONLY", "scope": SCOPE,
            "fixed_route_packet": CONFIG["route_pin"], "archives": ARCHIVES,
            "totals": CONFIG["totals"], "objects": rows, "http": HTTP_OBSERVATIONS,
            "worker": digest(WORKER_SOURCE), "workflow": digest(WORKFLOW_SOURCE),
            "current_review": digest(REVIEW_SOURCE), "actual_head": os.environ["GITHUB_SHA"],
            "actual_run_id": os.environ["GITHUB_RUN_ID"], "actual_job": os.environ["GITHUB_JOB"],
            "actual_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "original_native_filesystem_modes": "UNRECORDED_NOT_INFERRED_FROM_ZIP",
            "current_restoration_permissions": 420,
            "native_calls": 0, "provider_calls": 0, "git_writes": 0,
            "mathematical_credit": 0, "component_admission": False,
            "data_elapsed_ns_before_export": time.monotonic_ns() - START_NS,
            "elapsed_scope": "bootstrap entry through original archive metadata capture; excludes stdout and artifact upload"}
        inventory = {
            "schema": "p196-fixed-original-provider-zip-inventory-v1", "scope": SCOPE,
            "archives": inventories, "selected_only_decompressed": True,
            "unselected_payload_bytes_decompressed": 0, "files_extracted": 0,
            "native_calls": 0, "provider_calls": 0}
        documents = [("CAPTURE.json", json_bytes(capture)), ("INVENTORY.json", json_bytes(inventory))]
        require(all(len(raw) <= LIMITS["max_document_bytes"] for _name, raw in documents),
                "COMPLETE_METADATA_DOCUMENT_BOUND")
        for name, raw in documents:
            exact_write(name, raw)
        lines, bundle_id = make_lines(documents, documents[1][1])
        emit_lines(lines)
        status.update({"status": "PASS_COMPLETE_CAPTURE_AND_STDOUT", "bundle_id": bundle_id,
                       "documents": [{"path": name, **digest(raw)} for name, raw in documents],
                       "wire_bytes": sum(len(line) for line in lines)})
        return 0
    except BaseException as error:
        status.update({"status": "FAILED_DATA_ONLY", "error_type": type(error).__name__,
                       "error_label": str(error) if isinstance(error, RecoveryError) else "FIXED_DATA_CAPTURE_ERROR",
                       "http": HTTP_OBSERVATIONS})
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        status["worker_elapsed_ns"] = time.monotonic_ns() - START_NS
        status["elapsed_scope"] = "bootstrap entry through capture and attempted primary stdout; excludes final status serialization/export and artifact upload"
        status_raw = json_bytes(status)
        exact_write("CAPTURE_STATUS.json", status_raw)
        emit_final_status(status_raw)

if __name__ == "__main__":
    if main() != 0:
        raise SystemExit(1)
