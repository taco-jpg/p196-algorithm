#!/usr/bin/env python3
"""Native34: preserve native33 pre-entry quota failure and invoke only never-entered sources."""
import base64, gzip, hashlib, json, os, re, resource, shutil, signal
import subprocess, sys, tarfile, time, traceback, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path
REPO="taco-jpg/p196-algorithm"
BRANCH="research/494839-cp126-source-progress"
WORKFLOW="research-494839-native311-once.yml"
TARGETS=["acfd21bc6a5b7134b9388469f5c300824f2e9ad4","f15bc18ad02f6289c623b4766378932dd2a17c75","a827e3018f9ea26f54790d947e17d64ef6bf5424","44c5c1f61ea598a8276a17188430e7311824f687","cd1091899526ed81c80228377c907edaa445545f","f873bc57b297b153fc8d5287dd2c605be8c8e868","64b736181dd21e4afa431e874cbb3c584def3325","0553d804ea634dc07f400ff08bf13a7d4074f86f","1a2db44468c7f6a0e17885924be48c4381ed53d4","3f0f13726f23ca08c203ca7002dd503ef31e59c9","da9c01d47300b3b015b237e84f2e062852315af4","ade1354f021f760a36c901a959df84d690c66fff","ca7558bb88f53d35aa6c1699cac70057a520d756","69344cbaf1ad76b3d6a8457fbd6ca7bbe0dbbd6f","d8ccfcba0945cbf886bb552c844eda7476059742","81114c4d72e0154eeb8c296503ecd005f8dc4c5e","2cc7b7329de2c4147e32a35edb41058e6c04ce5e","237b73e2e2fe48367837f9c2fe41094a1433a331","d258c19da360645f98f43f5eee4ca6b96e3cea7f","801dfc365fa70fbc21e8c93246d4f194424211c5","a3cf65e1b191be92f2a05d1d2a56e996f5cb8169","c30f96e9c1b2d93b2444fc2065db22683bbb4c15","221d4a6a4a0e36f5cc7917d2f708d7e3f113ba87","5a11bad0ffa532eab532a6328ea5e48ec3d512c9","5594dfe2f77405f24ee74b8168848d89972af5f3","403f01c159aa3f6f5a35b3c4eca6b0ca4b147d54","1502b2db747728d4da060f33cb2493eb199bd677","03f3703295313cd7f9c49f1fc16b2344cb511ae6","0f53fb9e878240f1a10253e34499437def415c9f","32bf7b7f263de2bbd350d1c11913e88d28234db7","85aede5b081db6e516a1d238a1f12ee0b3650067","52ad7553974b307de4bf5944d2c969e4ed4db4ae","195a4508193c1d5229b41c2d06df949196b78fd9","2ccc9c3b131e09b9361adc374f6221e964a9f146","7969e4b3ae6b7f153a3d4f52059886ed40caf395","17e91aa606aa30b4b1b31f3089b3bc3355d0489e","31f83a56a438c654673eecd153a77ffbcc70078e","80d0b28325e768dddc6bc58be26ac361cf67213e","024dd6691633e5fc3b0971ad717a5c40ee337723","cb1502805f2451fb9e944cd037aa7c1da419714e","3fea7eae48de2ae1e2cb7f297fd200caeda74a06","71dc55584982d148bc72c22fb7341d5dbdcfdf9f","ffb03e52cb00fe16bc447191d65989a17d2d57b0","a2cdc3ca6d7e4e83c22806d546e581c946e96c1b","f754ff101ce9558478bcd7f1ac05e1da1f45bf7c","dfc30bf81207a894f3cb23133530fbdf867e4c96","bbe589c22b65bc64cd7d1e912ad6c11fc124be6a","6e0fdeb1cf179b8d487e8b6e9083d9da6eccf1cb","be4f7665cb79034b822d2b5c99d079617a1a97c5","fa47cb6cb29b048d6ca6b3a3e7de2b8168d7c926","5abb34ba5de370d59dd2f658be5fd2fed50e1f52","1c65d84b622133640c2ceb53d62b7fb7d18c1ba8","907175e74b4192ade7ed1549f452c228998e18b2","77a8698c59e27a301539d292dfb09e54714daa9a","a8acec73ac451590c0a39b6dba8104bdd763f946","7d312e32f3dd64fdff04cf178d4d91e994a194e5","e3d53833722d913aacc9ea3716c55a1e665561d7","af61db80054c377878b0b523b54481516cd89f95","bf7827e17dd71861f90ea5b1680a027580deeba6","1633b01f73f8cd64f15832c15794f1f8a1bf918b","e30f459fd2a0d68b35ac4c26fc87499c447bb0ed","448be55d6032bf404de7f5273636a2689e085381","6dbd2af54b4ff61ab4b9fefb5cfba6ecf64cf7eb","c6f30122c110ebc3fad23a68e05fdbd5cbea08b1","01963388245a8b79597dcb5bb65540c30054fbda"]
FROZEN_TARGET_COUNT=65
OFFICIAL_SDK_MODULES=("Std","Lean")
NATIVE33_INDEX_PIN={"git_blob":"8c9b949140cbc194b42f8c5e8f588d922b1acaf4","bytes":1727,"sha256":"15e59c1bd01d8ac49ed228de93554c3aaa32485eb5ec893dad06d12426b741f2"}
NATIVE33_FAILURE_PIN={"git_blob":"f11b86952f58ffea844a44ab059f8ae25960f1df","bytes":1101,"sha256":"43b873cbe91cf7c2b3131b2a0b18f38f4bf6fd4ccd7b2649e6930b4bdb224da4"}
NATIVE33_EVENT_PIN={"git_blob":"4be7c77930cda1fb635bbffffbb9646451e32a12","bytes":425,"sha256":"4eb6973ecef433650de5927722f09c07950b0b9eb3ba4cd4f0ad296337ab7f56"}
NATIVE33_SUBJECTS_PIN={"git_blob":"c2c0d6efa465f6bbcf628e56d26acf64055bb085","bytes":64440,"sha256":"c228b77f6ba13d357614706938d4c3421f65a78121c544f0e721d1e1748bd71e"}
NATIVE33_QUOTA_RESET=1798557392
NATIVE32_INDEX_PIN={"git_blob":"76fd21797b4ce39cba37008d7894ba02c35f9e00","bytes":221014,"sha256":"1e58cea6355cf9fa1552b9f608fa2b2e6b9e5a214a1224b8f1f0dd456e3a6628"}
NATIVE32_BATCH_PIN={"git_blob":"0f8f7da41c04a25cfe1c691cc302e0b7466794be","bytes":57710,"sha256":"e8d1735bff799204530f30b6b1cfe16cd125cce8df363fa9bb17626063df4b1d"}
NATIVE32_SUBJECTS_PIN={"git_blob":"4adcc47e8e0f1d54040d5cb2f461c0b26d0cab31","bytes":55177,"sha256":"a0e321119bec4eaa853dfc24961741920e36897626ec316211b7b179d991b85f"}
NATIVE32_CONSUMED=["13a78f7df0884927582a6e87dbec875cae6b824f","80dbef4c3ab46beb1fd7e2c796c38aab7e6e6b0f","f9c1b74b57b3fa6a295872f8bb18f1cc3738f33c","419d71e822f63539f2af4da38a62a6b39e2a2371","5341e74481aa9dd969fba34a0d5c4d837351c32b","d204728bb604dbc2cfacdf671be87d0f8c15f197","6124a29f58269ee833c7f84a6afb71f80cb80bdb","58437eb4e246d264b3587f67e0b8063a16ebbae3","eee298e9fd4d513057feb910e9d9f9b33336c199","352b532e3b74f5ac5a961d4c0e7eab5b810ac069","8806dfc0a13100c088c77aa80f931a7edcf3dbea","71e0a3320f14cb741cd908f8a40e2dcad30c612f","a9e811353883d0607aaaeacdaa4ac709dca92dc3","30b22ad80d419e10838cc16b52905a78b7419488","ea89c349d564357dea19b597f87ffdfbd520c6aa","3ecc3d264e04e474c34176b5a0523ca3440e9f9d","3810d913821045657cc56a4aaa5679598a97512e","76f4b7cc5edfca46ef5a0fccd76709c2b449ccc3"]
NATIVE32_STATUSES=["REJECTED","PASS","PASS","PASS","PASS","REJECTED","PASS","REJECTED","PASS","REJECTED","REJECTED","PASS","PASS","REJECTED","REJECTED","REJECTED","REJECTED","PASS"]
NATIVE32_UNINVOKED=["f15bc18ad02f6289c623b4766378932dd2a17c75","a827e3018f9ea26f54790d947e17d64ef6bf5424","44c5c1f61ea598a8276a17188430e7311824f687","cd1091899526ed81c80228377c907edaa445545f","64b736181dd21e4afa431e874cbb3c584def3325","0553d804ea634dc07f400ff08bf13a7d4074f86f","1a2db44468c7f6a0e17885924be48c4381ed53d4","3f0f13726f23ca08c203ca7002dd503ef31e59c9","ade1354f021f760a36c901a959df84d690c66fff","69344cbaf1ad76b3d6a8457fbd6ca7bbe0dbbd6f","d8ccfcba0945cbf886bb552c844eda7476059742","81114c4d72e0154eeb8c296503ecd005f8dc4c5e","2cc7b7329de2c4147e32a35edb41058e6c04ce5e","237b73e2e2fe48367837f9c2fe41094a1433a331","d258c19da360645f98f43f5eee4ca6b96e3cea7f","801dfc365fa70fbc21e8c93246d4f194424211c5","c30f96e9c1b2d93b2444fc2065db22683bbb4c15","221d4a6a4a0e36f5cc7917d2f708d7e3f113ba87","e562f3bff952bc8ca180c4de1c1bbffee1e77ce1","403f01c159aa3f6f5a35b3c4eca6b0ca4b147d54","1502b2db747728d4da060f33cb2493eb199bd677","c3488bcd43a28de2bba5b90a680848e7d325d8a3","7ed50c2e52196938963d395dab97cf35ed5c7f0f","85aede5b081db6e516a1d238a1f12ee0b3650067","52ad7553974b307de4bf5944d2c969e4ed4db4ae","195a4508193c1d5229b41c2d06df949196b78fd9","7969e4b3ae6b7f153a3d4f52059886ed40caf395","31f83a56a438c654673eecd153a77ffbcc70078e","80d0b28325e768dddc6bc58be26ac361cf67213e"]
NATIVE32_CONSUMPTION_PATHS=["originals/source_0/SOURCE_CONSUMED.json","originals/source_12/SOURCE_CONSUMED.json","originals/source_15/SOURCE_CONSUMED.json","originals/source_16/SOURCE_CONSUMED.json","originals/source_18/SOURCE_CONSUMED.json","originals/source_2/SOURCE_CONSUMED.json","originals/source_26/SOURCE_CONSUMED.json","originals/source_27/SOURCE_CONSUMED.json","originals/source_29/SOURCE_CONSUMED.json","originals/source_3/SOURCE_CONSUMED.json","originals/source_31/SOURCE_CONSUMED.json","originals/source_37/SOURCE_CONSUMED.json","originals/source_41/SOURCE_CONSUMED.json","originals/source_43/SOURCE_CONSUMED.json","originals/source_45/SOURCE_CONSUMED.json","originals/source_7/SOURCE_CONSUMED.json","originals/source_8/SOURCE_CONSUMED.json","originals/source_9/SOURCE_CONSUMED.json"]
NATIVE31_INDEX_PIN={"git_blob":"faa27ffee39a37acef6629e9f1225c6351635674","bytes":487215,"sha256":"39c86e876d04bfdfd3743ce4e3328e5f1656c02a74bbb5e6d10379944272d611"}
NATIVE31_BATCH_PIN={"git_blob":"ccffec18e7caad1831e33f3aca6f2c56a75a68fe","bytes":99546,"sha256":"8313e2cc0d82da7baa0b76ce8db71611159f2d5cf75fc7f318fdd772c0ac4369"}
NATIVE31_SUBJECTS_PIN={"git_blob":"d5060530c90ee4df5bb1f9e064b293fce4d9426a","bytes":54969,"sha256":"5fd70e213ca3615adeb45e2637c37474cdb560a1816ef7e0702c6a1792870bc7"}
NATIVE31_CONSUMED=["095101a173e920f21a6c812698263b31b9c07b15","c5cd463f912c34d4718b82002efbc49549d8a158","eac680f4942a1a3d7ab9e8210843ffd1f0abb7c2","0657a6036e20f54ea436dec3327f02820af42296","b299c43111d510fbff14c749e3d123c5244c7f1b","9e4979ad71108ade42025ce77d3f9da53fd7ba00","0dea206256b1797750fc97c17ba6a2c49e493f17","194364e55848830ab19b8361767e558934b27482","e851e6ee882a151c4f0947a653aed08f4fe19d12","bac707fa9c90151a9eb96393762fcbbff612bc79","f98924cc6e79efa3f3861534a1c8945a4352c1be","90477bdbc06c9a3387e38b64d4f6338cb683996b","4ae61e54a1aca37af3f5c132e1a96a6a47134895","46f7fba9903c3468afb98594bab70521a122a08d","ae8b97e059948773407062c937c4b08d2d669169","c460ae2b479f53bd6ae4fa63084ad85cc4feec54","6db8898c8cb9f433feaf650f21c73f9c5774b91b","afe97a4393177002dd00da98b77177eb9eabe1ca","50e5b0783dee9a2461932dcd162d57d15a44b526","cb823759dde4b030b4bce638de25d86a578854a5","0cb90b067eebeaf055d6eda373819a4be8300c2c","25eb7dbb9b0dae31c70ba66a3fa921110ddd53ab","13aecdddcff31783da35a73b92293f9a7f79a5b9","679ec2aafdbecdacc01d492ee4e436c6466ea157","2d5036ec4e6d0f82283004ac0100f14c99ef3634","604fa3d3ecb506c01033e3bebee8dac38809f9bc","579984e7f633cdb348508843096ccc299b99e4db","a790661116856c7af38ffc4d0cfaefc1c9abe118","5b54bea9c4405a4968468d8e86d2fe12e2348674","475d029bb44100b83175f24e388e44481c12c5fb","26880addf2eb6af89e30def6c20c1cd80bc39f94","b363eeae34dcda603adf24fbfb034d039de0ebcf"]
NATIVE31_STATUSES=["PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED","PASS","PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED","REJECTED","REJECTED","PASS","PASS","PASS","PASS","REJECTED","REJECTED","PASS","PASS"]
NATIVE31_UNINVOKED=["f15bc18ad02f6289c623b4766378932dd2a17c75","f9c1b74b57b3fa6a295872f8bb18f1cc3738f33c","a827e3018f9ea26f54790d947e17d64ef6bf5424","44c5c1f61ea598a8276a17188430e7311824f687","cd1091899526ed81c80228377c907edaa445545f","64b736181dd21e4afa431e874cbb3c584def3325","0553d804ea634dc07f400ff08bf13a7d4074f86f","6124a29f58269ee833c7f84a6afb71f80cb80bdb","1a2db44468c7f6a0e17885924be48c4381ed53d4","3f0f13726f23ca08c203ca7002dd503ef31e59c9","58437eb4e246d264b3587f67e0b8063a16ebbae3","ade1354f021f760a36c901a959df84d690c66fff","69344cbaf1ad76b3d6a8457fbd6ca7bbe0dbbd6f","d8ccfcba0945cbf886bb552c844eda7476059742","81114c4d72e0154eeb8c296503ecd005f8dc4c5e","2cc7b7329de2c4147e32a35edb41058e6c04ce5e","237b73e2e2fe48367837f9c2fe41094a1433a331","d258c19da360645f98f43f5eee4ca6b96e3cea7f","801dfc365fa70fbc21e8c93246d4f194424211c5"]
NATIVE31_CONSUMPTION_PATHS=["originals/source_0/SOURCE_CONSUMED.json","originals/source_1/SOURCE_CONSUMED.json","originals/source_10/SOURCE_CONSUMED.json","originals/source_11/SOURCE_CONSUMED.json","originals/source_12/SOURCE_CONSUMED.json","originals/source_13/SOURCE_CONSUMED.json","originals/source_15/SOURCE_CONSUMED.json","originals/source_16/SOURCE_CONSUMED.json","originals/source_17/SOURCE_CONSUMED.json","originals/source_19/SOURCE_CONSUMED.json","originals/source_2/SOURCE_CONSUMED.json","originals/source_20/SOURCE_CONSUMED.json","originals/source_22/SOURCE_CONSUMED.json","originals/source_23/SOURCE_CONSUMED.json","originals/source_26/SOURCE_CONSUMED.json","originals/source_27/SOURCE_CONSUMED.json","originals/source_28/SOURCE_CONSUMED.json","originals/source_3/SOURCE_CONSUMED.json","originals/source_30/SOURCE_CONSUMED.json","originals/source_34/SOURCE_CONSUMED.json","originals/source_35/SOURCE_CONSUMED.json","originals/source_36/SOURCE_CONSUMED.json","originals/source_39/SOURCE_CONSUMED.json","originals/source_4/SOURCE_CONSUMED.json","originals/source_41/SOURCE_CONSUMED.json","originals/source_45/SOURCE_CONSUMED.json","originals/source_49/SOURCE_CONSUMED.json","originals/source_5/SOURCE_CONSUMED.json","originals/source_6/SOURCE_CONSUMED.json","originals/source_7/SOURCE_CONSUMED.json","originals/source_8/SOURCE_CONSUMED.json","originals/source_9/SOURCE_CONSUMED.json"]
NATIVE30_INDEX_PIN={"git_blob":"8ff88430cb6d0c8f7a46713314221a2218ac31fb","bytes":481916,"sha256":"f7fd28239682fefac06e2e24313c5beeae1fe6693ebb1f770b8eaea71cfb39e3"}
NATIVE30_BATCH_PIN={"git_blob":"b02fa92fc4a0ab638ea3323260020b6adad51f12","bytes":96307,"sha256":"faf852692b3360e4143c064aa65f010919eab6ca93c98ca1c61cecbcd1643790"}
NATIVE30_SUBJECTS_PIN={"git_blob":"eb067a048331335310465e341f9cab4ab6c87dd2","bytes":39587,"sha256":"352617695133acec27c98a3deac8f55c53547fff2c4636dcf37ff7335a4ad36e"}
NATIVE30_CONSUMED=["7627c4fd05f6c555223e5f4d7f8ad2022a083b42","177be612fcb187e9c251f81fd558924ae15118ef","52305953fefc77679af711fba3a439797176d088","812a59f9aa208ca72177a62fbef598f0c1b681d9","de3a176ff4880f873dedc2cb0b8521ee980c43c2","b39ab870546c1d0ac96fb19ed357956c63493bf9","17bbdfd6ec887f8fb2f98cee016542a344842df2","a72d8aa75eebcd3f6b64f30ad2e6433ae96f8953","ed6bfcf85a792f85a5233defbfd5fa4e936b4789","99b4b046f8f98e8ff59bdc2b510304c457840916","ba22493bd5c95fde2570ac12b0316ffc20a3c8f6","027fc2bdd8c4601b7b98ff4d7169fe4279f115b4","0a63d96a03080d87440e6cfba45d5a3a04618b2a","2ac297ba7f25618d9db829c4b98a093c0fd9a76b","2313c81f272a2f5e77edd116dc73e2c148cff364","0115e117ae1ef1168319d49e6cbc534a831205db","070f05e063b534d3840314a276d26c6e5e6ff535","e3d20c14dc593b48b16fc5adfc31aa5db03367e2","1c7c4be85788a4d06885a71311f626229ecde29d","63bb46307b38c5dd995fdc591f1c6dd13bdf69b2","eb11e5cce6bf0e43898b0d2951ce3599d9115418","9860379aacc415d19a97b84f79be346c5e883cc7","024704113bc19899af305939a7af53a711153a64","3b9d1643a65bfb0e5de102bf66b952d39f47eff6","4948daf8c4ea525eaa1aca2a55ef1ba910f5fae5","17f0ac4912e52292bc1cf13370d06239984eb222","8c69ac617ff9ec95127e4f05dfc6e2282694e729","d48e685a4efe4345d035e60f9147cbb611e079e8","836f9379cd63c850fda4a408edada287cacedb54","57557bc16bf89b4ff5316b9dec189eda10539aa8","b21ca2973167f69237240866bb49ab3b28e53013","2f173d0fda45fe8e9c8f48a4b3cf2539af97a312","1e4f217a56ed60783e1f9a1022f585ea03f937e8","b7d607cd36a17eec609d597e2b4785a79579cb9e","8f5811e51331e990b3f4c69dffb0e5f5dba3be03"]
NATIVE30_STATUSES=["PASS","PASS","PASS","PASS","PASS","REJECTED","REJECTED","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED","REJECTED","REJECTED","PASS","REJECTED"]
NATIVE30_UNINVOKED=["c5cd463f912c34d4718b82002efbc49549d8a158","0657a6036e20f54ea436dec3327f02820af42296","b299c43111d510fbff14c749e3d123c5244c7f1b","9e4979ad71108ade42025ce77d3f9da53fd7ba00","e851e6ee882a151c4f0947a653aed08f4fe19d12","f98924cc6e79efa3f3861534a1c8945a4352c1be","90477bdbc06c9a3387e38b64d4f6338cb683996b"]
NATIVE30_CONSUMPTION_PATHS=["originals/source_0/SOURCE_CONSUMED.json","originals/source_1/SOURCE_CONSUMED.json","originals/source_10/SOURCE_CONSUMED.json","originals/source_11/SOURCE_CONSUMED.json","originals/source_12/SOURCE_CONSUMED.json","originals/source_13/SOURCE_CONSUMED.json","originals/source_14/SOURCE_CONSUMED.json","originals/source_15/SOURCE_CONSUMED.json","originals/source_16/SOURCE_CONSUMED.json","originals/source_17/SOURCE_CONSUMED.json","originals/source_18/SOURCE_CONSUMED.json","originals/source_2/SOURCE_CONSUMED.json","originals/source_20/SOURCE_CONSUMED.json","originals/source_21/SOURCE_CONSUMED.json","originals/source_22/SOURCE_CONSUMED.json","originals/source_23/SOURCE_CONSUMED.json","originals/source_24/SOURCE_CONSUMED.json","originals/source_25/SOURCE_CONSUMED.json","originals/source_26/SOURCE_CONSUMED.json","originals/source_27/SOURCE_CONSUMED.json","originals/source_3/SOURCE_CONSUMED.json","originals/source_30/SOURCE_CONSUMED.json","originals/source_31/SOURCE_CONSUMED.json","originals/source_32/SOURCE_CONSUMED.json","originals/source_33/SOURCE_CONSUMED.json","originals/source_34/SOURCE_CONSUMED.json","originals/source_35/SOURCE_CONSUMED.json","originals/source_37/SOURCE_CONSUMED.json","originals/source_4/SOURCE_CONSUMED.json","originals/source_40/SOURCE_CONSUMED.json","originals/source_41/SOURCE_CONSUMED.json","originals/source_5/SOURCE_CONSUMED.json","originals/source_7/SOURCE_CONSUMED.json","originals/source_8/SOURCE_CONSUMED.json","originals/source_9/SOURCE_CONSUMED.json"]
NATIVE29_LOG_PIN={"git_blob":"f3443a57f1c188c095510009e71d36d8a440512d","bytes":22410,"sha256":"69e76fd004926094eeb4bfb0967c683c60887af37dfc836b5f4f747df53517f9"}
NATIVE29_UNINVOKED=["7627c4fd05f6c555223e5f4d7f8ad2022a083b42","177be612fcb187e9c251f81fd558924ae15118ef","52305953fefc77679af711fba3a439797176d088","812a59f9aa208ca72177a62fbef598f0c1b681d9","de3a176ff4880f873dedc2cb0b8521ee980c43c2","b39ab870546c1d0ac96fb19ed357956c63493bf9","c5cd463f912c34d4718b82002efbc49549d8a158","17bbdfd6ec887f8fb2f98cee016542a344842df2","a72d8aa75eebcd3f6b64f30ad2e6433ae96f8953","ed6bfcf85a792f85a5233defbfd5fa4e936b4789","99b4b046f8f98e8ff59bdc2b510304c457840916","ba22493bd5c95fde2570ac12b0316ffc20a3c8f6","027fc2bdd8c4601b7b98ff4d7169fe4279f115b4","0a63d96a03080d87440e6cfba45d5a3a04618b2a","2ac297ba7f25618d9db829c4b98a093c0fd9a76b","2313c81f272a2f5e77edd116dc73e2c148cff364","0115e117ae1ef1168319d49e6cbc534a831205db","070f05e063b534d3840314a276d26c6e5e6ff535","e3d20c14dc593b48b16fc5adfc31aa5db03367e2"]
NATIVE28_LOG_PIN={"git_blob":"4bc6b4a8865f7b0124370a81214426df2d452e68","bytes":7251794,"sha256":"768e732755c55d9f6d0161823785f9ab47fd6180475188fbdadd9252a593a6a8"}
NATIVE28_BATCH_PIN={"git_blob":"780e367bd86c2cdf8127e69a8145daad7471a686","bytes":89261,"sha256":"1d0d3fc41c784ac84a470e8b0d2f0ff833f8298914c6eeaa0c28eccbeb69db4b"}
NATIVE28_CONSUMED=["cd193d851f6ce0d0c0ba3dc140c964d6ed9f8ce5","bbd81e9c55689e5a22483f649efef2f1f0fb00e3","47b788e7200a205488d2115fa4eac365a81f9de9","7a9d4070037453427f4ad21a7b1727bc7c826cba","0505b06f3c20d927b354e853738cd0cd2deba434","2b68cc40c49851f3675b61b832bfdb7ac4586328","f38034987a540ab741237fa4bf30352da1ffb75b","8dcc20fcf71fabf5aa22fbf7174fd65516a864ca","6f3888d6c370881d56df737b30d17eab09d7a89e","39224f31a4e2dfe7628916745c52c10e0f358320","6264fdbb81dfe1d46f0b89cbe272882204a3f457","abe78aefedb22b2b97498f47d60d68b2b9f688ca","667ba5a2ac9ed4cc11e8face10527efcf9208aaa","c60775112a2f7d2fbd8ebff1b9a4b76fc8bf7b3c","c842114b9c9ae8c8cb39cc415638ccdc3cd342de","dbb7f00b06a52745c269a270efd294a4a4980dde","4f604f5ab589c36d1a69e5946eace7d819ea25f4","c2ffce4a042474a44966b473e0835ba13672fc6b","547849b079a03707667e1fd502985ddc88b189a5","5203eb3e6deb0cec4f0dcad000b7c0785ee515fd","015fdc3383c8f0a10654e4c2292cd69b7f1e1e92","824d5114c6a205818e423a75cce89dee53fad6da","7a79870372534d59035d1c4465a8131351b92006","5605ea77bbfbeae386ef6881ea0a7c2d12b86c8f","3a7c3ebc468478ae0c16f0f7b8d18c29176970a1","fa73e9f3ec9525e0e88a2a526beec1e946fa9c75","c76330414cbce5f02475b4286726952014c44a83","edafb8c7e8ca83cdf12583343f43fffaedf8a5e4","0b3a61c661a1f7ab065f1fe04fd6f85e430cbe17"]
NATIVE28_STATUSES=["REJECTED","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED","PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED","PASS","PASS","PASS","REJECTED","REJECTED","PASS","PASS","PASS","PASS"]
NATIVE28_UNINVOKED=["52305953fefc77679af711fba3a439797176d088","c5cd463f912c34d4718b82002efbc49549d8a158"]
NATIVE28_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_10/SOURCE_CONSUMED.json","source_11/SOURCE_CONSUMED.json","source_13/SOURCE_CONSUMED.json","source_14/SOURCE_CONSUMED.json","source_15/SOURCE_CONSUMED.json","source_16/SOURCE_CONSUMED.json","source_17/SOURCE_CONSUMED.json","source_18/SOURCE_CONSUMED.json","source_19/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_20/SOURCE_CONSUMED.json","source_21/SOURCE_CONSUMED.json","source_22/SOURCE_CONSUMED.json","source_23/SOURCE_CONSUMED.json","source_24/SOURCE_CONSUMED.json","source_25/SOURCE_CONSUMED.json","source_27/SOURCE_CONSUMED.json","source_28/SOURCE_CONSUMED.json","source_29/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_30/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json","source_8/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"]
NATIVE27_LOG_PIN={"git_blob":"da6847c67ed52b59b820f1afd407aab4feb6768c","bytes":22409,"sha256":"dc962957533998f08e38079871916e37dad4cbf9232b0559fdc827265fcac4c6"}
NATIVE27_UNINVOKED=["cd193d851f6ce0d0c0ba3dc140c964d6ed9f8ce5","bbd81e9c55689e5a22483f649efef2f1f0fb00e3","47b788e7200a205488d2115fa4eac365a81f9de9","7a9d4070037453427f4ad21a7b1727bc7c826cba","0505b06f3c20d927b354e853738cd0cd2deba434","2b68cc40c49851f3675b61b832bfdb7ac4586328","f38034987a540ab741237fa4bf30352da1ffb75b","8dcc20fcf71fabf5aa22fbf7174fd65516a864ca","6f3888d6c370881d56df737b30d17eab09d7a89e"]
NATIVE26_LOG_PIN={"git_blob":"549cc0a864ddf5ce11889850e2dbcebcf21382e5","bytes":4766522,"sha256":"e369acb44ef85b47cfd33b4e16504d1ffab32a7a66c7dd86a02326d750b5803d"}
NATIVE26_CONSUMED=["dbb822c59ce108f6a65286b00dbf043b873264df","655614f640fa4a3b6a063bcc44549fc6f761c31a","ebe2bc4613b4e4d1956a4abcf9d11ba035b64d36","86c84da31ca713720e3579e8bf31853739855f13","9c02f1a09878975cdd614adc46ee60ec582c3503","4c666bb094204c49c2517faec60ba44d04152d65","59edb2c92d325ebafd8a6930efba65fc8925e418","799c15d204bdaee1eef4cc84415df5dae76eb4aa","c6ce9c312321c1a9a2f110f526edb9224e5f499c","1f792f99853509b9fc94297816873778ae8b73ee","5dd975814c09319a8e356a552d0af8a70ed7485f","b0553475a8ef5631e354980b2612c8c88e9a18a2","6c32d32951259bb124491a24ce27ce9e5f629411"]
NATIVE26_STATUSES=["PASS","REJECTED","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED","PASS","PASS","PASS","PASS"]
NATIVE26_UNINVOKED=[]
NATIVE26_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_10/SOURCE_CONSUMED.json","source_11/SOURCE_CONSUMED.json","source_12/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json","source_8/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"]
NATIVE25_LOG_PIN={"git_blob":"c3510a0771a3e35d60352d38e91d25dc6761d6a5","bytes":5115921,"sha256":"04eb0618b9393cfb05027d157946ffc9d7c3c83751f4fecab513a576d85f90ab"}
NATIVE25_CONSUMED=["7a68452991de6dd637567a7c34b682f6d84a90a6","4b22a2f744632cc407d0491242b667b5b721b371","42ac60111de7ec310882c84814b47ffbfc2323a9","31f00d32112666da6280fe0a0c817ae71035bc3b","8d2615774ec5d1683fce0fa78420ace1ae3fb9bf","2bc40bdd4e84a0f6e85381a6f8be816780126c26","26d4f7360d22ce9b9dd01a549f16bcbf64bbf468","f942803db4d9277d92c1b09086a7c74d7d884841","8f881357d3e9902fb099ca793b3bf45cd6611ced","20f0dad7809bbffd66efbf88c62bea0e74beda4f","ebef5b2e376a83c64a347a8b3ca7d4d57221202b","7c324963cee11b18b6639dd596a8f562aa679036","797dc722c19f833c39cec7b48e21c03b88889b8d"]
NATIVE25_STATUSES=["PASS","REJECTED","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED","PASS","PASS"]
NATIVE25_UNINVOKED=["86c84da31ca713720e3579e8bf31853739855f13","4c666bb094204c49c2517faec60ba44d04152d65","59edb2c92d325ebafd8a6930efba65fc8925e418"]
NATIVE25_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_10/SOURCE_CONSUMED.json","source_11/SOURCE_CONSUMED.json","source_14/SOURCE_CONSUMED.json","source_15/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json","source_8/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"]
NATIVE24_LOG_PIN={"git_blob":"449ffecd3945ae72d4b2f7c3a2aedb7ea2e3046e","bytes":22284,"sha256":"2c953b6b2efbdb27df74a82e57146edeacec34d042d7b2d15b0e4d56693bd01c"}
NATIVE24_UNINVOKED=["7a68452991de6dd637567a7c34b682f6d84a90a6","4b22a2f744632cc407d0491242b667b5b721b371","86c84da31ca713720e3579e8bf31853739855f13","42ac60111de7ec310882c84814b47ffbfc2323a9","31f00d32112666da6280fe0a0c817ae71035bc3b","8d2615774ec5d1683fce0fa78420ace1ae3fb9bf","2bc40bdd4e84a0f6e85381a6f8be816780126c26","26d4f7360d22ce9b9dd01a549f16bcbf64bbf468","f942803db4d9277d92c1b09086a7c74d7d884841","8f881357d3e9902fb099ca793b3bf45cd6611ced","20f0dad7809bbffd66efbf88c62bea0e74beda4f"]
NATIVE23_LOG_PIN={"git_blob":"02b989fc85e53ce4cb7274dfbada5eb673fbb114","bytes":7843501,"sha256":"057108cf7815718f4a545670aa561051d10de8f5ca65c0a7b43eba91caf7bdcc"}
NATIVE23_CONSUMED=["ccac1060ad1ba180965dbfcddb005d93d84c3349","7122a526af3e7d115e0ad6632245ed5caf7c7f1f","d6c08ea093de9363463cf0b0877be6e933550c42","668a14e106aa456195168e288119035c1509c0a5","701c1d526cd4d58856047fb00d622f6cd85d4d52","5c8dd02ef0d89981b4cd964550101c1e7a79dbdd","2dc81be51ed986e12013df4bcf1dd62cb8d3241e","b5e4f2afa8c76d6aac9db78db080a810bc0839cb","1bf8831e55e0375e4a8d5fb7e88abb362706292c","b5135df5b2205852fe722ff0be07878de0d6c13c","23fda78f022dc1441e2e90410583da5526f47fef"]
NATIVE23_STATUSES=["PASS","PASS","REJECTED","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS"]
NATIVE23_UNINVOKED=["4b22a2f744632cc407d0491242b667b5b721b371","86c84da31ca713720e3579e8bf31853739855f13"]
NATIVE23_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_10/SOURCE_CONSUMED.json","source_11/SOURCE_CONSUMED.json","source_12/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json","source_8/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"]
NATIVE22_LOG_PIN={"git_blob":"f1e859c26104c04baab595860b2d4666d3674095","bytes":4489852,"sha256":"41abdfe5dfe395d4c9b50f424531634c5c863b3b4fe694266c27172c78ec7707"}
NATIVE22_CONSUMED=["20c055a8055733304ae24709855ec75b20e0666c","fab1b6ef74f3aaa333fcb165bb35bc955e926f52","1793b10512eacac28ca76c52bad92a812b0a478f","9bc990aec1aeb58ac22a2cabb102c2c7f5c16950","53186c045539e475e1a8623f670f71a9b7d84ae9","ee50f84c78d3df937f02dae156d1da9f39455005","f6df306fade54847b5630f07ff9c4d7578ebca97","5a9da4604831da346a1be1975b528cf125ea4bff","e590fd00b5b8ab87b3312a494011344654c45b64","5b33c183f2334a9e2ab154c8cfe29d3e6c254548","f2ea91e685b4e67647a366f49629afc921fc910a"]
NATIVE22_STATUSES=["PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED","REJECTED","REJECTED","PASS","PASS"]
NATIVE22_UNINVOKED=["66d93224ee397ab2d1db820ff6593bb205e414c2","d6c08ea093de9363463cf0b0877be6e933550c42","2dc81be51ed986e12013df4bcf1dd62cb8d3241e"]
NATIVE22_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_10/SOURCE_CONSUMED.json","source_12/SOURCE_CONSUMED.json","source_13/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_8/SOURCE_CONSUMED.json"]
NATIVE21_LOG_PIN={"git_blob":"69e5e71e8995c2d5a01787217733fcb44584dd6f","bytes":2385566,"sha256":"4eae1aab5f5c14a207d6ae8bb511ea27e2d8efb2cfd2f593668837747edb4810"}
NATIVE21_CONSUMED=["99cf4b60a9092dcf73d7917cd1d05d9910922936","78d964bce9681f935e6185d222d162e9f413fe7c","2ef862584ca7456d26bafcd54cc2c0d2e8b17ad9","79cf2566cf624974f4192ca6548f5c0af2a4543f"]
NATIVE21_STATUSES=["PASS","REJECTED","REJECTED","REJECTED"]
NATIVE21_UNINVOKED=["fab1b6ef74f3aaa333fcb165bb35bc955e926f52","9bc990aec1aeb58ac22a2cabb102c2c7f5c16950","ee50f84c78d3df937f02dae156d1da9f39455005","f6df306fade54847b5630f07ff9c4d7578ebca97","66d93224ee397ab2d1db820ff6593bb205e414c2"]
NATIVE21_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json"]
NATIVE20_LOG_PIN={"git_blob":"0ada691ffe7e4c6358b962d7910f3f5c843799f7","bytes":22337,"sha256":"ad754db9173dc89fb9720525d8519b18ba591ad326cf4dad2ee93e07d42eb1e4"}
NATIVE19_LOG_PIN={"git_blob":"baabfc1def2b262f4e35f75ce38ec1a4f5fc7483","bytes":8232054,"sha256":"b0273611a030edc491b63a5493c329de1f393449c02df3cb75a04f403865c661"}
NATIVE19_CONSUMED=["da635a35a71913249d700f8ab03715c72093e7e6","44f4ca823b3428ab57a84ac108409486c2cdaa16","b18eee8708826a5187edb2330ec44ad5066a49fa","d29d41201c52341919546d5494a8596bd7ad8dd6","a8f742e0f03e2eff0e44a69bd0857a28a52ad8dc","dad5e4f005443ae76f188bf44966816a0a18126a","f7058f75ef5d12ae6e4a0966e3348441d1dc874f","7e5a7080a6e82162b0a982ff74642e7b81946079","14d69750e0c431bb1153af8889815833e6269e3d","b4fdb01e02f7b7946148f42d8baee171bf7df4f5","c2706eeedb09a1dcf929fee499fdfc3b4b03f153","53cd79432625796e192b2481ba2bf54d1ee1564b","0b8254ebf2b9ab4bc9fc112bf0bbcd141f284d27","73dc34401d3f99af5d2bfd0f86f609298d67077e","8319aa971e5aab0189f1ac37862732289fd93cd2"]
NATIVE19_STATUSES=["PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED","PASS","PASS","PASS","PASS","PASS","PASS"]
NATIVE19_UNINVOKED=[]
NATIVE19_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_10/SOURCE_CONSUMED.json","source_11/SOURCE_CONSUMED.json","source_12/SOURCE_CONSUMED.json","source_13/SOURCE_CONSUMED.json","source_14/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json","source_8/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"]
NATIVE18_LOG_PIN={"git_blob":"d814882c5da9f62a294ff2ad9f69d9dd59c4ba67","bytes":3476428,"sha256":"89dd0e4ed03447d68a3e14f7398cbca472ee9437e117b72211df00f0759e370a"}
NATIVE18_CONSUMED=["e43ef9072d83466e0ffb864b3982ccebdc0c1913","30964fce3ef7d28f12930aad41f63876c8a4e4a3","15b189507f6623631dcd935222e5d0e2d8024f1f","eee0da579584e32c7f05d111c5645ea94ec6d51d","853d46e1edb1c5c20cc3636cc7fdd8cb9205dd08","aa2609bf824ab51ed620db14fc27d76f6a0e436e","ee6bd1a20110346f340731cae526eb10fef6398b","32da5bb930f27804845a457cc02f6aba90a58c1b"]
NATIVE18_STATUSES=["PASS","PASS","REJECTED","PASS","REJECTED","REJECTED","PASS","REJECTED"]
NATIVE18_UNINVOKED=["44f4ca823b3428ab57a84ac108409486c2cdaa16","63bc6f6652f5b8280d92c37c7dc4b04c3561f04e","f7058f75ef5d12ae6e4a0966e3348441d1dc874f"]
NATIVE18_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_8/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"]
NATIVE17_LOG_PIN={"git_blob":"3650c5518d5638da440094b2471ea89de2474638","bytes":5715090,"sha256":"3ff7f8e0ea7730b8f59e594d9e5658f0f9afd28b040dc92f072e0874f0a3593b"}
NATIVE17_CONSUMED=["4b0e89bebe2407121bf5619add2a94769282cbb7","f9bda0ec4821491adff60fea50bd56ca5b866ea3","c021b7897a2a5bd1f3d068fa61a976b1752e3509","3cc1504ddd27f6c6d02bc6ff8ba150fa976900d1","6e515e52c71d7cb7789f0fdb513ea56343f3aa46","af6b33b69ae1a7210d94ab27b6be3042ea233e78","178174638ec2db50a95bd6bcb9489af88bc70788","99fa24c42a0c7b8c1ca286ba1e103a26f91d0bdc","1af509df4460a81941fdeb2af12a141beffdfa0c","88a3e5df32abcf3d2c91435ee26642107c5475e4","00466c230d71228e820ce0271aed24d4cac764a6","a5158e87c50ddd09814e8206be01dca19b7663d7","e8c9c77aaecf1b63aceb83930fc9c2c8117a2d4e","26f4176e7492896f513c955e496213ece8e91772","f00b6eb5eeeffecddfcd4e083bedaabe4215eab4","772790047c5c80292640ae1b9dd468f2170fcdf6"]
NATIVE17_STATUSES=["PASS","PASS","PASS","PASS","PASS","REJECTED","PASS","REJECTED","PASS","PASS","PASS","PASS","PASS","PASS","PASS","PASS"]
NATIVE17_UNINVOKED=["8754c2af6f45f683cfbf74c7938937166aa14bc7","bcf965cdd9b2388e6b118e22dd094fbfc1cde448"]
NATIVE17_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_11/SOURCE_CONSUMED.json","source_12/SOURCE_CONSUMED.json","source_13/SOURCE_CONSUMED.json","source_14/SOURCE_CONSUMED.json","source_15/SOURCE_CONSUMED.json","source_16/SOURCE_CONSUMED.json","source_17/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"]
NATIVE16_LOG_PIN={"git_blob":"93ef7686f60cb33f32888ec638f8e9d49e80595c","bytes":4720528,"sha256":"1ce83233fdc91ed71d488e6e1d3c4a00faa72aef536079c6557a4aac6c643987"}
NATIVE16_CONSUMED=["f44a2bdedf353fe471a8743f9a68f3f6d2e4caf2","4a667458a3c9ba7ba8077672fdb5eaf63a5d3893","1cd27727e5262c5febde08b63f1884ab02f63355","debf92d49c105f3941c2ae9e3faf1b5d3f26916c","e4eb622e03a3dd30e4ac896fff268567e5810b3e","8d7bbd4ec21ba47435ae28c8c67a8eac86f4022a","6408abdb56abd40d900c4ecdd5bb77aacc088484","a764421694376510829ecd88a93b7108eadaa608","06269152ddfad4613adfd3d0c78d8d082fe05e72","6d2d300adbc4d87683c860d7bc1a85f74ece740f","3c44530e2b7e526abffdcb03e01e336a22f6601b","01cb7534ce901ef4b6a93b51f0225d657a89432a","66e8b662f6cbe165d4bf8dc59929ce2d73c5e1f2","a86a0f34fab41a0a0a34beb88dedb5cff11ec1ad"]
NATIVE16_STATUSES=["PASS","PASS","REJECTED","PASS","REJECTED","REJECTED","REJECTED","PASS","REJECTED","PASS","PASS","PASS","PASS","PASS"]
NATIVE16_UNINVOKED=["3cc1504ddd27f6c6d02bc6ff8ba150fa976900d1","af6b33b69ae1a7210d94ab27b6be3042ea233e78","178174638ec2db50a95bd6bcb9489af88bc70788","99fa24c42a0c7b8c1ca286ba1e103a26f91d0bdc","8754c2af6f45f683cfbf74c7938937166aa14bc7","bcf965cdd9b2388e6b118e22dd094fbfc1cde448"]
NATIVE16_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_13/SOURCE_CONSUMED.json","source_15/SOURCE_CONSUMED.json","source_16/SOURCE_CONSUMED.json","source_17/SOURCE_CONSUMED.json","source_18/SOURCE_CONSUMED.json","source_19/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"]
NATIVE15_LOG_PIN={"git_blob":"b1e4fdb68eef7f6e4b714dc04238023cdbb9713e","bytes":3663133,"sha256":"71e7ef56553b806672fc4d77d396399119509df4a37f4db32d6e537d7987bf44"}
NATIVE15_CONSUMED=["f980c13a36b14bd05e3cfcc6b667ff8a5d96fcee","df00599c8c000064fd16d2ea18b9933bf8d98de2","eab97894398896c372eb29e54f6bdbef6ba9b87f","37aaba8a7c7924632d683522f7c8523b7168ae0c","9d8b41f0229d3c1398a9239ae1e23bc5d5df089b","9004027f1b8ad78be75fc46b6a38f4ac13f04397","bd0fb29127c08148e8a44ecec73a7bee01ebb51a","509fa8126bf0bb2f9c8de6d9c34ee961de347b13","6b9dbeecffb452f2a7d0fb1314768e0815e60f63","26187f490488a2ca5c1ad83b5dcf6c9081806d7f"]
NATIVE15_STATUSES=["PASS","PASS","PASS","REJECTED","PASS","REJECTED","PASS","REJECTED","PASS","REJECTED"]
NATIVE15_UNINVOKED=["4a667458a3c9ba7ba8077672fdb5eaf63a5d3893","1cd27727e5262c5febde08b63f1884ab02f63355","e4eb622e03a3dd30e4ac896fff268567e5810b3e","8d7bbd4ec21ba47435ae28c8c67a8eac86f4022a","3cc1504ddd27f6c6d02bc6ff8ba150fa976900d1","6408abdb56abd40d900c4ecdd5bb77aacc088484","af6b33b69ae1a7210d94ab27b6be3042ea233e78","178174638ec2db50a95bd6bcb9489af88bc70788","99fa24c42a0c7b8c1ca286ba1e103a26f91d0bdc","8754c2af6f45f683cfbf74c7938937166aa14bc7","bcf965cdd9b2388e6b118e22dd094fbfc1cde448"]
NATIVE15_CONSUMPTION_PATHS=["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_13/SOURCE_CONSUMED.json","source_14/SOURCE_CONSUMED.json","source_18/SOURCE_CONSUMED.json","source_19/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json"]
HERE=Path(__file__).resolve().parent
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-native311-originals"
OUT.mkdir(parents=True,exist_ok=False)
TOKEN=os.environ.get("GITHUB_TOKEN","")
API="https://api.github.com/repos/"+REPO
class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")
        nxt=super().redirect_request(req,fp,code,msg,headers,newurl)
        if nxt is not None: nxt.remove_header("Authorization")
        return nxt
OPENER=urllib.request.build_opener(SafeRedirect())
def require(value,message):
    if not value: raise RuntimeError(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def blobsha(data): return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def check(data,pin,label):
    require(len(data)==pin["bytes"] and sha(data)==pin["sha256"],label+": size/SHA256")
    if pin.get("git_blob"): require(blobsha(data)==pin["git_blob"],label+": Git blob")
    return data
def save(path,obj):
    with path.open("x",encoding="utf-8") as f:
        json.dump(obj,f,indent=2,sort_keys=True);f.write("\n");f.flush();os.fsync(f.fileno())
TRANSPORT_EVENT_COUNT=0
def transport_event(kind,fields):
    global TRANSPORT_EVENT_COUNT
    TRANSPORT_EVENT_COUNT+=1
    record={"schema":"P196_TRANSPORT_EVENT_V1","kind":kind,
            "automatic_retry":False,**fields}
    print("P196_TRANSPORT_EVENT "+json.dumps(record,sort_keys=True),flush=True)
    try:
        folder=OUT/"transport"
        folder.mkdir(exist_ok=True)
        save(folder/("event_%06d.json"%TRANSPORT_EVENT_COUNT),record)
    except OSError:
        print("P196_TRANSPORT_EVENT_FILE_UNAVAILABLE",flush=True)
def request(url,auth=False):
    require(url.startswith("https://"),"HTTPS required")
    headers={"User-Agent":"p196-native311-reviewed","Accept":"application/vnd.github+json"}
    if auth:
        require(urllib.parse.urlsplit(url).hostname=="api.github.com" and bool(TOKEN),"Token host")
        headers["Authorization"]="Bearer "+TOKEN
    try:
        return OPENER.open(urllib.request.Request(url,headers=headers),timeout=60)
    except urllib.error.HTTPError as exc:
        parsed=urllib.parse.urlsplit(url)
        response_headers=exc.headers or {}
        def safe_header(name):
            value=response_headers.get(name)
            return None if value is None else str(value)[:128]
        transport_event("HTTP_ERROR",{
            "host":parsed.hostname,"path":parsed.path[:512],
            "http_status":int(exc.code),
            "rate_limit_remaining":safe_header("X-RateLimit-Remaining"),
            "rate_limit_reset":safe_header("X-RateLimit-Reset"),
            "rate_limit_resource":safe_header("X-RateLimit-Resource"),
            "retry_after":safe_header("Retry-After"),
            "request_id":safe_header("X-GitHub-Request-Id")})
        raise
def api(url):
    with request(url,True) as f: return json.load(f)
BLOB_CACHE={}
BLOB_CACHE_BYTES=0
BLOB_CACHE_LIMIT=64*1024*1024
def remember_blob(key,data):
    global BLOB_CACHE_BYTES
    if len(data)<=BLOB_CACHE_LIMIT:
        previous=BLOB_CACHE.pop(key,None)
        if previous is not None: BLOB_CACHE_BYTES-=len(previous)
        while BLOB_CACHE and BLOB_CACHE_BYTES+len(data)>BLOB_CACHE_LIMIT:
            first=next(iter(BLOB_CACHE))
            BLOB_CACHE_BYTES-=len(BLOB_CACHE.pop(first))
        BLOB_CACHE[key]=data
        BLOB_CACHE_BYTES+=len(data)
    return data
def checkout_blob(pin):
    key=pin["git_blob"]
    require(re.fullmatch(r"[0-9a-f]{40}",key) is not None,"Pinned Git blob name")
    env=dict(os.environ)
    for name in ("GITHUB_TOKEN","GH_TOKEN"): env.pop(name,None)
    env["GIT_NO_LAZY_FETCH"]="1"
    env["GIT_NO_REPLACE_OBJECTS"]="1"
    env["GIT_TERMINAL_PROMPT"]="0"
    env["GIT_OPTIONAL_LOCKS"]="0"
    try:
        result=subprocess.run(["git","--no-replace-objects","cat-file","blob",key],
            cwd=HERE,env=env,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,
            timeout=20,check=False)
    except (OSError,subprocess.TimeoutExpired) as exc:
        transport_event("CHECKOUT_BLOB_UNAVAILABLE",{
            "git_blob":key,"error_type":type(exc).__name__})
        return None
    if result.returncode!=0: return None
    return check(result.stdout,pin,"Checkout Git payload")
def get_blob(pin):
    key=pin["git_blob"]
    if key in BLOB_CACHE:
        return check(BLOB_CACHE[key],pin,"Cached Git payload")
    data=checkout_blob(pin)
    if data is not None:
        return remember_blob(key,data)
    p=api(API+"/git/blobs/"+key)
    require(p.get("sha")==key and p.get("encoding")=="base64","API blob identity")
    data=check(base64.b64decode("".join(p["content"].split()),validate=True),pin,"Git payload")
    return remember_blob(key,data)
def download(url,path,pin,auth=False):
    total=0;h=hashlib.sha256()
    with request(url,auth) as src,path.open("xb") as dst:
        while True:
            b=src.read(1048576)
            if not b: break
            total+=len(b);require(total<=pin["bytes"],"Oversize download");h.update(b);dst.write(b)
        dst.flush();os.fsync(dst.fileno())
    require(total==pin["bytes"] and h.hexdigest()==pin["sha256"],"Download identity")
def git(*args): return subprocess.check_output(["git",*args],cwd=HERE,text=True).strip()
def guard(raw,activation):
    require(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository")
    require(os.environ.get("GITHUB_REF_NAME")==BRANCH,"Branch")
    require(os.environ.get("GITHUB_EVENT_NAME")=="push","Push required")
    require(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","No reruns")
    require(activation.get("target_git_blobs")==TARGETS,"Activation targets")
    require(activation.get("manifest_sha256")==sha(raw),"Activation manifest")
    require(activation.get("root_authorized_original") is True,"Root activation")
    require(activation.get("status")=="ROOT_ACTIVATE_NATIVE34_CONTINUATION","Inactive")
    require(time.time()>=NATIVE33_QUOTA_RESET,"Original native33 recorded quota window must have elapsed")
    head=git("rev-parse","HEAD")
    require(head==os.environ["GITHUB_SHA"],"Checkout identity")
    require(git("show","-s","--format=%P",head).split()==[activation["expected_plan_parent"]],"Parent")
    root=Path(git("rev-parse","--show-toplevel"))
    changed=git("diff-tree","--no-commit-id","--name-only","-r",head).splitlines()
    require(changed==[str((HERE/"ACTIVATE.json").relative_to(root))],"Only activation may change")
    runs=api(API+"/actions/workflows/"+WORKFLOW+"/runs?branch="+urllib.parse.quote(BRANCH,safe="")+"&per_page=100")
    previous_id=52545275889
    require(activation.get("previous_original_run")==previous_id,"Frozen native33 pre-entry outcome")
    require(runs.get("total_count")==34,"Unexpected prior/concurrent run")
    require({x["id"] for x in runs["workflow_runs"]}=={52448870767,52449393743,52450382738,52451662678,52453517585,52454353619,52455611212,52456871301,52457346703,52458786426,52462276985,52466842427,52469849803,52471788093,52473992723,52475480902,52477368336,52479801166,52484520640,52488167979,52489589763,52491845197,52494890566,52498090387,52499500782,52501595173,52503979098,52509862283,52513015862,52518922243,52531279701,52539383127,previous_id,int(os.environ["GITHUB_RUN_ID"])},"Run identities")
    previous=api(API+"/actions/runs/"+str(previous_id))
    require(previous["status"]=="completed" and previous["conclusion"]=="failure" and previous["run_attempt"]==1,"Previous terminal outcome")
    require(previous["head_sha"]=="f8eea139daa8ad046b669f2a765a8eeaf62588b5","Previous source identity")
    native33_index_raw=get_blob(NATIVE33_INDEX_PIN)
    native33_index=json.loads(native33_index_raw)
    require(native33_index.get("file_count")==4 and len(native33_index["files"])==4,"Exact native33 zero-entry evidence index size")
    native33_files={x["path"]:x for x in native33_index["files"]}
    require(len(native33_files)==4 and set(native33_files)=={"originals/CONTROLLER_FAILURE.json","originals/transport/event_000001.json","ORIGINAL_JOB_LOG.txt","ARTIFACT_METADATA.json"},"Exact native33 evidence paths")
    require(native33_index["run_id"]==previous_id and native33_index["activation"]==previous["head_sha"],"Exact native33 evidence run and head")
    require(native33_index["selected_source_count"]==52 and native33_index["consumed_sources"]==[] and native33_index["provider_invocations"]==0 and native33_index["source_invocations"]==0 and native33_index["ordered_axiom_audits"]==0,"Native33 entered no source or provider")
    native33_failure_raw=get_blob(NATIVE33_FAILURE_PIN)
    check(native33_failure_raw,native33_files["originals/CONTROLLER_FAILURE.json"],"Original native33 indexed failure")
    native33_failure=json.loads(native33_failure_raw)
    require(native33_failure["error_type"]=="HTTPError" and native33_failure["automatic_retry_allowed"] is False and native33_failure["consumed_sources"]==[],"Exact native33 original failure")
    require({"file":"controller.py","function":"guard","line":226} in native33_failure["frames"],"Native33 failure preceded source entry")
    native33_event_raw=get_blob(NATIVE33_EVENT_PIN)
    check(native33_event_raw,native33_files["originals/transport/event_000001.json"],"Original native33 indexed transport event")
    native33_event=json.loads(native33_event_raw)
    require(native33_event["kind"]=="HTTP_ERROR" and native33_event["http_status"]==403 and native33_event["rate_limit_resource"]=="core" and native33_event["rate_limit_remaining"]=="0" and native33_event["rate_limit_reset"]==str(NATIVE33_QUOTA_RESET),"Exact native33 quota event")
    require(native33_event["host"]=="api.github.com" and native33_event["path"]=="/repos/"+REPO+"/actions/workflows/"+WORKFLOW+"/runs" and native33_event["automatic_retry"] is False,"Original native33 live history transport failure")
    native33_subjects=json.loads(get_blob(NATIVE33_SUBJECTS_PIN))["subjects"]
    require(len(native33_subjects)==52 and len({x["source"]["git_blob"] for x in native33_subjects})==52,"Frozen native33 selection")
    require(all(x["source"]["git_blob"] in TARGETS for x in native33_subjects),"Unchanged never-invoked native33 sources retained")
    (OUT/"PREVIOUS_NATIVE33_CONTROLLER_FAILURE.json").write_bytes(native33_failure_raw)
    (OUT/"PREVIOUS_NATIVE33_TRANSPORT_EVENT.json").write_bytes(native33_event_raw)
    native32_index_raw=get_blob(NATIVE32_INDEX_PIN)
    native32_index=json.loads(native32_index_raw)
    require(native32_index.get("file_count")==836 and len(native32_index["files"])==836,"Exact native32 evidence index size")
    native32_files={x["path"]:x for x in native32_index["files"]}
    require(len(native32_files)==836,"Unique native32 evidence paths")
    native32_raw=get_blob(NATIVE32_BATCH_PIN)
    check(native32_raw,native32_files["originals/BATCH_RECEIPT.json"],"Original native32 indexed batch")
    native32_batch=json.loads(native32_raw)
    native32_subjects=json.loads(get_blob(NATIVE32_SUBJECTS_PIN))["subjects"]
    require(len(native32_subjects)==47,"Frozen native32 selection")
    require(native32_batch["selected_source_count"]==47 and native32_batch["accepted_provider_invocations"]==0 and native32_batch["automatic_reentry_allowed"] is False,"Exact native32 original scope")
    require([x["source"]["git_blob"] for x in native32_batch["results"]]==NATIVE32_CONSUMED,"Exact native32 consumed identities")
    require([x["status"] for x in native32_batch["results"]]==NATIVE32_STATUSES,"Exact native32 original dispositions")
    require(len(NATIVE32_CONSUMED)==18 and NATIVE32_STATUSES.count("PASS")==9 and NATIVE32_STATUSES.count("REJECTED")==9,"Native32 original counts")
    require(native32_batch["uninvoked"]==NATIVE32_UNINVOKED and len(NATIVE32_UNINVOKED)==29,"Exact native32 uninvoked sources")
    require([x["source"]["git_blob"] for x in native32_batch["blocked"]]==NATIVE32_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native32_batch["blocked"]),"Native32 blocked sources never entered")
    native32_paths=sorted(p for p in native32_files if p.startswith("originals/source_") and p.endswith("/SOURCE_CONSUMED.json"))
    require(native32_paths==NATIVE32_CONSUMPTION_PATHS and len(native32_paths)==18,"Exact native32 original consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native32_batch["results"] if x["status"]=="PASS")==40,"Exact native32 clean audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native32_batch["results"]),"One native32 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native32_batch["results"]),"No consumed native32 source repeated")
    for result in native32_batch["results"]:
        positions=[i for i,target in enumerate(native32_subjects) if target["module"]==result["module"]]
        require(len(positions)==1,"Unique original native32 subject")
        index=positions[0];target=native32_subjects[index];prefix="originals/source_"+str(index)+"/"
        require(result["source"]==target["source"],"Original native32 source binding")
        consumed=json.loads(get_blob(native32_files[prefix+"SOURCE_CONSUMED.json"]))
        require(consumed["target"]==target and consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False,"Original native32 consumption binding")
        original_receipt=json.loads(get_blob(native32_files[prefix+"RECEIPT.json"]))
        require(original_receipt==result,"Original native32 receipt/batch agreement")
        if result["status"]=="PASS":
            stdout=get_blob(native32_files[prefix+"STDOUT.txt"])
            require(audits(stdout.decode("utf-8"),target["audits"])==result["printed_axioms"],"Original native32 ordered clean audits")
            obj=native32_files[prefix+target["module"].split(".")[-1]+".olean"]
            require({k:obj[k] for k in ("git_blob","bytes","sha256")}==result["candidate_object"],"Original native32 adopted object identity")
    (OUT/"PREVIOUS_NATIVE32_ORIGINAL_BATCH.json").write_bytes(native32_raw)
    native31_index_raw=get_blob(NATIVE31_INDEX_PIN)
    native31_index=json.loads(native31_index_raw)
    require(native31_index.get("file_count")==904 and len(native31_index["files"])==904,"Exact native31 evidence index size")
    native31_files={x["path"]:x for x in native31_index["files"]}
    require(len(native31_files)==904,"Unique native31 evidence paths")
    native31_raw=get_blob(NATIVE31_BATCH_PIN)
    check(native31_raw,native31_files["originals/BATCH_RECEIPT.json"],"Original native31 indexed batch")
    native31_batch=json.loads(native31_raw)
    native31_subjects=json.loads(get_blob(NATIVE31_SUBJECTS_PIN))["subjects"]
    require(len(native31_subjects)==51,"Frozen native31 selection")
    require(native31_batch["selected_source_count"]==51 and native31_batch["accepted_provider_invocations"]==0 and native31_batch["automatic_reentry_allowed"] is False,"Exact native31 original scope")
    require([x["source"]["git_blob"] for x in native31_batch["results"]]==NATIVE31_CONSUMED,"Exact native31 consumed identities")
    require([x["status"] for x in native31_batch["results"]]==NATIVE31_STATUSES,"Exact native31 original dispositions")
    require(len(NATIVE31_CONSUMED)==32 and NATIVE31_STATUSES.count("PASS")==25 and NATIVE31_STATUSES.count("REJECTED")==7,"Native31 original counts")
    require(native31_batch["uninvoked"]==NATIVE31_UNINVOKED and len(NATIVE31_UNINVOKED)==19,"Exact native31 uninvoked sources")
    require([x["source"]["git_blob"] for x in native31_batch["blocked"]]==NATIVE31_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native31_batch["blocked"]),"Native31 blocked sources never entered")
    native31_paths=sorted(p for p in native31_files if p.startswith("originals/source_") and p.endswith("/SOURCE_CONSUMED.json"))
    require(native31_paths==NATIVE31_CONSUMPTION_PATHS and len(native31_paths)==32,"Exact native31 original consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native31_batch["results"] if x["status"]=="PASS")==91,"Exact native31 clean audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native31_batch["results"]),"One native31 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native31_batch["results"]),"No consumed native31 source repeated")
    for result in native31_batch["results"]:
        positions=[i for i,target in enumerate(native31_subjects) if target["module"]==result["module"]]
        require(len(positions)==1,"Unique original native31 subject")
        index=positions[0];target=native31_subjects[index];prefix="originals/source_"+str(index)+"/"
        require(result["source"]==target["source"],"Original native31 source binding")
        consumed=json.loads(get_blob(native31_files[prefix+"SOURCE_CONSUMED.json"]))
        require(consumed["target"]==target and consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False,"Original native31 consumption binding")
        original_receipt=json.loads(get_blob(native31_files[prefix+"RECEIPT.json"]))
        require(original_receipt==result,"Original native31 receipt/batch agreement")
        if result["status"]=="PASS":
            stdout=get_blob(native31_files[prefix+"STDOUT.txt"])
            require(audits(stdout.decode("utf-8"),target["audits"])==result["printed_axioms"],"Original native31 ordered clean audits")
            obj=native31_files[prefix+target["module"].split(".")[-1]+".olean"]
            require({k:obj[k] for k in ("git_blob","bytes","sha256")}==result["candidate_object"],"Original native31 adopted object identity")
    (OUT/"PREVIOUS_NATIVE31_ORIGINAL_BATCH.json").write_bytes(native31_raw)
    native30_index_raw=get_blob(NATIVE30_INDEX_PIN)
    native30_index=json.loads(native30_index_raw)
    require(native30_index.get("file_count")==947 and len(native30_index["files"])==947,"Exact native30 evidence index size")
    native30_files={x["path"]:x for x in native30_index["files"]}
    require(len(native30_files)==947,"Unique native30 evidence paths")
    native30_raw=get_blob(NATIVE30_BATCH_PIN)
    check(native30_raw,native30_files["originals/BATCH_RECEIPT.json"],"Original native30 indexed batch")
    native30_batch=json.loads(native30_raw)
    native30_subjects=json.loads(get_blob(NATIVE30_SUBJECTS_PIN))["subjects"]
    require(len(native30_subjects)==42,"Frozen native30 selection")
    require(native30_batch["selected_source_count"]==42 and native30_batch["accepted_provider_invocations"]==0 and native30_batch["automatic_reentry_allowed"] is False,"Exact native30 original scope")
    require([x["source"]["git_blob"] for x in native30_batch["results"]]==NATIVE30_CONSUMED,"Exact native30 consumed identities")
    require([x["status"] for x in native30_batch["results"]]==NATIVE30_STATUSES,"Exact native30 original dispositions")
    require(len(NATIVE30_CONSUMED)==35 and NATIVE30_STATUSES.count("PASS")==29 and NATIVE30_STATUSES.count("REJECTED")==6,"Native30 original counts")
    require(native30_batch["uninvoked"]==NATIVE30_UNINVOKED and len(NATIVE30_UNINVOKED)==7,"Exact native30 uninvoked sources")
    require([x["source"]["git_blob"] for x in native30_batch["blocked"]]==NATIVE30_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native30_batch["blocked"]),"Native30 blocked sources never entered")
    native30_paths=sorted(p for p in native30_files if p.startswith("originals/source_") and p.endswith("/SOURCE_CONSUMED.json"))
    require(native30_paths==NATIVE30_CONSUMPTION_PATHS and len(native30_paths)==35,"Exact native30 original consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native30_batch["results"] if x["status"]=="PASS")==86,"Exact native30 clean audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native30_batch["results"]),"One native30 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native30_batch["results"]),"No consumed native30 source repeated")
    for result in native30_batch["results"]:
        positions=[i for i,target in enumerate(native30_subjects) if target["module"]==result["module"]]
        require(len(positions)==1,"Unique original native30 subject")
        index=positions[0];target=native30_subjects[index];prefix="originals/source_"+str(index)+"/"
        require(result["source"]==target["source"],"Original native30 source binding")
        consumed=json.loads(get_blob(native30_files[prefix+"SOURCE_CONSUMED.json"]))
        require(consumed["target"]==target and consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False,"Original native30 consumption binding")
        original_receipt=json.loads(get_blob(native30_files[prefix+"RECEIPT.json"]))
        require(original_receipt==result,"Original native30 receipt/batch agreement")
        if result["status"]=="PASS":
            stdout=get_blob(native30_files[prefix+"STDOUT.txt"])
            require(audits(stdout.decode("utf-8"),target["audits"])==result["printed_axioms"],"Original native30 ordered clean audits")
            obj=native30_files[prefix+target["module"].split(".")[-1]+".olean"]
            require({k:obj[k] for k in ("git_blob","bytes","sha256")}==result["candidate_object"],"Original native30 adopted object identity")
    (OUT/"PREVIOUS_NATIVE30_ORIGINAL_BATCH.json").write_bytes(native30_raw)
    native29_log=get_blob(NATIVE29_LOG_PIN)
    native29_lines=native29_log.decode("utf-8").splitlines()
    native29_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native29_lines if "P196_CLOUD_FILE " in line]
    native29_chunks=[json.loads(line.split("P196_CLOUD_CHUNK ",1)[1]) for line in native29_lines if "P196_CLOUD_CHUNK " in line]
    require(sorted(x["path"] for x in native29_metadata)==["CONTROLLER_FAILURE.json","transport/event_000001.json"],"Exact native29 two-file pre-entry outcome")
    require(not any(x["path"].endswith("SOURCE_CONSUMED.json") for x in native29_metadata) and
            not any(x["path"]=="BATCH_RECEIPT.json" for x in native29_metadata),"Native29 consumed no source and entered no batch")
    import zlib
    native29_failure_chunks=[x for x in native29_chunks if x["path"]=="CONTROLLER_FAILURE.json"]
    require(len(native29_failure_chunks)==1 and native29_failure_chunks[0]["index"]==0,"Unique native29 original failure chunk")
    native29_failure_raw=zlib.decompress(base64.b64decode(native29_failure_chunks[0]["data"],validate=True))
    native29_failure_meta=[x for x in native29_metadata if x["path"]=="CONTROLLER_FAILURE.json"][0]
    check(native29_failure_raw,native29_failure_meta,"Native29 original failure")
    require(blobsha(native29_failure_raw)=="075a4f3d4583ad4fa1e328355143142a018403b7","Native29 failure Git identity")
    native29_failure=json.loads(native29_failure_raw)
    require(native29_failure.get("error_type")=="HTTPError" and native29_failure.get("consumed_sources")==[] and
            native29_failure.get("automatic_retry_allowed") is False,"Exact native29 zero-consumption HTTP outcome")
    require(any(x.get("function")=="guard" for x in native29_failure["frames"]) and
            not any(x.get("function") in ("restore","invoke") for x in native29_failure["frames"]),"Native29 failed in guard before restoration")
    native29_event_chunks=[x for x in native29_chunks if x["path"]=="transport/event_000001.json"]
    require(len(native29_event_chunks)==1 and native29_event_chunks[0]["index"]==0,"Unique native29 original transport chunk")
    native29_event_raw=zlib.decompress(base64.b64decode(native29_event_chunks[0]["data"],validate=True))
    native29_event_meta=[x for x in native29_metadata if x["path"]=="transport/event_000001.json"][0]
    check(native29_event_raw,native29_event_meta,"Native29 original transport")
    require(blobsha(native29_event_raw)=="e1566d4209db2f90b191f4985b51072ca600b89a","Native29 transport Git identity")
    native29_event=json.loads(native29_event_raw)
    require(native29_event.get("kind")=="HTTP_ERROR" and native29_event.get("http_status")==403 and
            native29_event.get("rate_limit_remaining")=="0" and native29_event.get("rate_limit_resource")=="core" and
            native29_event.get("rate_limit_reset")=="1798546589" and native29_event.get("automatic_retry") is False and
            native29_event.get("host")=="api.github.com" and
            native29_event.get("path")=="/repos/"+REPO+"/actions/workflows/"+WORKFLOW+"/runs","Exact native29 observed core-limit outcome")
    (OUT/"PREVIOUS_NATIVE29_PREENTRY_FAILURE.json").write_bytes(native29_failure_raw)
    (OUT/"PREVIOUS_NATIVE29_TRANSPORT_EVENT.json").write_bytes(native29_event_raw)
    native28_log=get_blob(NATIVE28_LOG_PIN)
    native28_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native28_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native28_metadata),"Native28 reached the original batch outcome")
    native28_batch_meta=[x for x in native28_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native28_batch_meta)==1,"Unique original native28 batch")
    native28_raw=get_blob(NATIVE28_BATCH_PIN)
    check(native28_raw,native28_batch_meta[0],"Native28 original log/batch binding")
    native28_batch=json.loads(native28_raw)
    require(native28_batch["selected_source_count"]==31 and native28_batch["accepted_provider_invocations"]==0 and native28_batch["automatic_reentry_allowed"] is False,"Exact native28 once-only scope")
    require([x["source"]["git_blob"] for x in native28_batch["results"]]==NATIVE28_CONSUMED,"Complete native28 consumed identities")
    require([x["status"] for x in native28_batch["results"]]==NATIVE28_STATUSES,"Exact native28 original outcomes")
    require(len(native28_batch["results"])==29 and NATIVE28_STATUSES.count("PASS")==24 and NATIVE28_STATUSES.count("REJECTED")==5,"Native28 twenty-four accepted and five rejected originals")
    require(native28_batch["uninvoked"]==NATIVE28_UNINVOKED and len(NATIVE28_UNINVOKED)==2,"Exact native28 uninvoked dependents")
    require([x["source"]["git_blob"] for x in native28_batch["blocked"]]==NATIVE28_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native28_batch["blocked"]),"Native28 blocked sources never entered")
    require(sorted(x["path"] for x in native28_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE28_CONSUMPTION_PATHS and len(NATIVE28_CONSUMPTION_PATHS)==29,"Exact native28 source-consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native28_batch["results"] if x["status"]=="PASS")==98,"Native28 accepted audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native28_batch["results"]),"One native28 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native28_batch["results"]),"No native28 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE28_ORIGINAL_BATCH.json").write_bytes(native28_raw)
    native26_log=get_blob(NATIVE26_LOG_PIN)
    native26_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native26_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native26_metadata),"Native26 reached the original batch outcome")
    native26_batch_meta=[x for x in native26_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native26_batch_meta)==1,"Unique original native26 batch")
    native26_raw=get_blob({"git_blob":"d260703bc1f83268509579fd53955accd45ebe13","bytes":39368,"sha256":"3c33f4482327f90c5fdce6d7e553089e95013da495a7278024ff657920e7475f"})
    check(native26_raw,native26_batch_meta[0],"Native26 original log/batch binding")
    native26_batch=json.loads(native26_raw)
    require(native26_batch["selected_source_count"]==13 and native26_batch["accepted_provider_invocations"]==0 and native26_batch["automatic_reentry_allowed"] is False,"Exact native26 once-only scope")
    require([x["source"]["git_blob"] for x in native26_batch["results"]]==NATIVE26_CONSUMED,"Complete native26 consumed identities")
    require([x["status"] for x in native26_batch["results"]]==NATIVE26_STATUSES,"Exact native26 original outcomes")
    require(len(native26_batch["results"])==13 and NATIVE26_STATUSES.count("PASS")==11 and NATIVE26_STATUSES.count("REJECTED")==2,"Native26 eleven accepted and two rejected originals")
    require(native26_batch["uninvoked"]==NATIVE26_UNINVOKED and len(NATIVE26_UNINVOKED)==0,"Exact native26 uninvoked dependents")
    require([x["source"]["git_blob"] for x in native26_batch["blocked"]]==NATIVE26_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native26_batch["blocked"]),"Native26 blocked sources never entered")
    require(sorted(x["path"] for x in native26_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE26_CONSUMPTION_PATHS and len(NATIVE26_CONSUMPTION_PATHS)==13,"Exact native26 source-consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native26_batch["results"] if x["status"]=="PASS")==45,"Native26 accepted audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native26_batch["results"]),"One native26 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native26_batch["results"]),"No native26 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE26_ORIGINAL_BATCH.json").write_bytes(native26_raw)
    native25_log=get_blob(NATIVE25_LOG_PIN)
    native25_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native25_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native25_metadata),"Native25 reached the original batch outcome")
    native25_batch_meta=[x for x in native25_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native25_batch_meta)==1,"Unique original native25 batch")
    native25_raw=get_blob({"git_blob":"b007ae1bdcc4f83b51ff1da8a8d729b2d65e853d","bytes":42843,"sha256":"e472a6ce47307e0af695f8f997c463631fdef252ab0a4a510617f8cc1d9f5208"})
    check(native25_raw,native25_batch_meta[0],"Native25 original log/batch binding")
    native25_batch=json.loads(native25_raw)
    require(native25_batch["selected_source_count"]==16 and native25_batch["accepted_provider_invocations"]==0 and native25_batch["automatic_reentry_allowed"] is False,"Exact native25 once-only scope")
    require([x["source"]["git_blob"] for x in native25_batch["results"]]==NATIVE25_CONSUMED,"Complete native25 consumed identities")
    require([x["status"] for x in native25_batch["results"]]==NATIVE25_STATUSES,"Exact native25 original outcomes")
    require(len(native25_batch["results"])==13 and NATIVE25_STATUSES.count("PASS")==11 and NATIVE25_STATUSES.count("REJECTED")==2,"Native25 eleven accepted and two rejected originals")
    require(native25_batch["uninvoked"]==NATIVE25_UNINVOKED and len(NATIVE25_UNINVOKED)==3,"Exact native25 uninvoked dependents")
    require([x["source"]["git_blob"] for x in native25_batch["blocked"]]==NATIVE25_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native25_batch["blocked"]),"Native25 blocked sources never entered")
    require(sorted(x["path"] for x in native25_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE25_CONSUMPTION_PATHS and len(NATIVE25_CONSUMPTION_PATHS)==13,"Exact native25 source-consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native25_batch["results"] if x["status"]=="PASS")==48,"Native25 accepted audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native25_batch["results"]),"One native25 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native25_batch["results"]),"No native25 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE25_ORIGINAL_BATCH.json").write_bytes(native25_raw)
    native27_log=get_blob(NATIVE27_LOG_PIN)
    native27_lines=native27_log.decode("utf-8").splitlines()
    native27_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native27_lines if "P196_CLOUD_FILE " in line]
    native27_chunks=[json.loads(line.split("P196_CLOUD_CHUNK ",1)[1]) for line in native27_lines if "P196_CLOUD_CHUNK " in line]
    require(sorted(x["path"] for x in native27_metadata)==["CONTROLLER_FAILURE.json","transport/event_000001.json"],"Exact native27 two-file pre-entry outcome")
    require(not any(x["path"].endswith("SOURCE_CONSUMED.json") for x in native27_metadata) and
            not any(x["path"]=="BATCH_RECEIPT.json" for x in native27_metadata),"Native27 consumed no source and entered no batch")
    import zlib
    native27_failure_chunks=[x for x in native27_chunks if x["path"]=="CONTROLLER_FAILURE.json"]
    require(len(native27_failure_chunks)==1 and native27_failure_chunks[0]["index"]==0,"Unique native27 original failure chunk")
    native27_failure_raw=zlib.decompress(base64.b64decode(native27_failure_chunks[0]["data"],validate=True))
    native27_failure_meta=[x for x in native27_metadata if x["path"]=="CONTROLLER_FAILURE.json"][0]
    check(native27_failure_raw,native27_failure_meta,"Native27 original failure")
    require(blobsha(native27_failure_raw)=="c01423174c73af6d9730de4c2f6863db732dd9a2","Native27 failure Git identity")
    native27_failure=json.loads(native27_failure_raw)
    require(native27_failure.get("error_type")=="HTTPError" and native27_failure.get("consumed_sources")==[] and
            native27_failure.get("automatic_retry_allowed") is False,"Exact native27 zero-consumption HTTP outcome")
    require(any(x.get("function")=="guard" for x in native27_failure["frames"]) and
            not any(x.get("function") in ("restore","invoke") for x in native27_failure["frames"]),"Native27 failed in guard before restoration")
    native27_event_chunks=[x for x in native27_chunks if x["path"]=="transport/event_000001.json"]
    require(len(native27_event_chunks)==1 and native27_event_chunks[0]["index"]==0,"Unique native27 original transport chunk")
    native27_event_raw=zlib.decompress(base64.b64decode(native27_event_chunks[0]["data"],validate=True))
    native27_event_meta=[x for x in native27_metadata if x["path"]=="transport/event_000001.json"][0]
    check(native27_event_raw,native27_event_meta,"Native27 original transport")
    require(blobsha(native27_event_raw)=="165ca80db44294c78895273aa37655102bed8470","Native27 transport Git identity")
    native27_event=json.loads(native27_event_raw)
    require(native27_event.get("kind")=="HTTP_ERROR" and native27_event.get("http_status")==403 and
            native27_event.get("rate_limit_remaining")=="0" and native27_event.get("rate_limit_resource")=="core" and
            native27_event.get("rate_limit_reset")=="1798542988" and native27_event.get("automatic_retry") is False and
            native27_event.get("host")=="api.github.com" and
            native27_event.get("path")=="/repos/"+REPO+"/actions/workflows/"+WORKFLOW+"/runs","Exact native27 observed core-limit outcome")
    (OUT/"PREVIOUS_NATIVE27_PREENTRY_FAILURE.json").write_bytes(native27_failure_raw)
    (OUT/"PREVIOUS_NATIVE27_TRANSPORT_EVENT.json").write_bytes(native27_event_raw)
    native24_log=get_blob(NATIVE24_LOG_PIN)
    native24_lines=native24_log.decode("utf-8").splitlines()
    native24_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native24_lines if "P196_CLOUD_FILE " in line]
    native24_chunks=[json.loads(line.split("P196_CLOUD_CHUNK ",1)[1]) for line in native24_lines if "P196_CLOUD_CHUNK " in line]
    require(sorted(x["path"] for x in native24_metadata)==["CONTROLLER_FAILURE.json","transport/event_000001.json"],"Exact native24 two-file pre-entry outcome")
    require(not any(x["path"].endswith("SOURCE_CONSUMED.json") for x in native24_metadata) and
            not any(x["path"]=="BATCH_RECEIPT.json" for x in native24_metadata),"Native24 consumed no source and entered no batch")
    import zlib
    native24_failure_chunks=[x for x in native24_chunks if x["path"]=="CONTROLLER_FAILURE.json"]
    require(len(native24_failure_chunks)==1 and native24_failure_chunks[0]["index"]==0,"Unique native24 original failure chunk")
    native24_failure_raw=zlib.decompress(base64.b64decode(native24_failure_chunks[0]["data"],validate=True))
    native24_failure_meta=[x for x in native24_metadata if x["path"]=="CONTROLLER_FAILURE.json"][0]
    check(native24_failure_raw,native24_failure_meta,"Native24 original failure")
    require(blobsha(native24_failure_raw)=="06bd2443d90c1452197d2e95ecce2d5a7b3d42c2","Native24 failure Git identity")
    native24_failure=json.loads(native24_failure_raw)
    require(native24_failure.get("error_type")=="HTTPError" and native24_failure.get("consumed_sources")==[] and
            native24_failure.get("automatic_retry_allowed") is False,"Exact native24 zero-consumption HTTP outcome")
    require(any(x.get("function")=="guard" for x in native24_failure["frames"]) and
            not any(x.get("function") in ("restore","invoke") for x in native24_failure["frames"]),"Native24 failed in guard before restoration")
    native24_event_chunks=[x for x in native24_chunks if x["path"]=="transport/event_000001.json"]
    require(len(native24_event_chunks)==1 and native24_event_chunks[0]["index"]==0,"Unique native24 original transport chunk")
    native24_event_raw=zlib.decompress(base64.b64decode(native24_event_chunks[0]["data"],validate=True))
    native24_event_meta=[x for x in native24_metadata if x["path"]=="transport/event_000001.json"][0]
    check(native24_event_raw,native24_event_meta,"Native24 original transport")
    require(blobsha(native24_event_raw)=="8506c756d67f502d413361c6de1295b6da468561","Native24 transport Git identity")
    native24_event=json.loads(native24_event_raw)
    require(native24_event.get("kind")=="HTTP_ERROR" and native24_event.get("http_status")==403 and
            native24_event.get("rate_limit_remaining")=="0" and native24_event.get("rate_limit_resource")=="core" and
            native24_event.get("rate_limit_reset")=="1798539387" and native24_event.get("automatic_retry") is False and
            native24_event.get("host")=="api.github.com" and
            native24_event.get("path")=="/repos/"+REPO+"/actions/workflows/"+WORKFLOW+"/runs","Exact native24 observed core-limit outcome")
    (OUT/"PREVIOUS_NATIVE24_PREENTRY_FAILURE.json").write_bytes(native24_failure_raw)
    (OUT/"PREVIOUS_NATIVE24_TRANSPORT_EVENT.json").write_bytes(native24_event_raw)
    require(isinstance(NATIVE21_LOG_PIN,dict) and
            all(isinstance(x,list) for x in (NATIVE21_CONSUMED,NATIVE21_STATUSES,
                NATIVE21_UNINVOKED,NATIVE21_CONSUMPTION_PATHS)),
            "Root must bind the exact native21 original evidence")
    require(isinstance(NATIVE22_LOG_PIN,dict) and
            all(isinstance(x,list) for x in (NATIVE22_CONSUMED,NATIVE22_STATUSES,
                NATIVE22_UNINVOKED,NATIVE22_CONSUMPTION_PATHS)),
            "Root must bind the exact native22 original evidence")
    require(isinstance(NATIVE23_LOG_PIN,dict) and
            all(isinstance(x,list) for x in (NATIVE23_CONSUMED,NATIVE23_STATUSES,
                NATIVE23_UNINVOKED,NATIVE23_CONSUMPTION_PATHS)),
            "Root must bind the exact native23 original evidence")
    native23_log=get_blob(NATIVE23_LOG_PIN)
    native23_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native23_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native23_metadata),"Native23 reached the original batch outcome")
    native23_batch_meta=[x for x in native23_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native23_batch_meta)==1,"Unique original native23 batch")
    native23_raw=get_blob({"git_blob":"76d8e5327bb787cb3e5ca59e6026fc1c33d51046","bytes":38951,"sha256":"47fcd4d73b2e8a224790950ce6e7c9657e7c9322d735e22d1f365917db9b3791"})
    check(native23_raw,native23_batch_meta[0],"Native23 original log/batch binding")
    native23_batch=json.loads(native23_raw)
    require(native23_batch["selected_source_count"]==13 and native23_batch["accepted_provider_invocations"]==0 and native23_batch["automatic_reentry_allowed"] is False,"Exact native23 once-only scope")
    require([x["source"]["git_blob"] for x in native23_batch["results"]]==NATIVE23_CONSUMED,"Complete native23 consumed identities")
    require([x["status"] for x in native23_batch["results"]]==NATIVE23_STATUSES,"Exact native23 original outcomes")
    require(len(native23_batch["results"])==11 and NATIVE23_STATUSES.count("PASS")==10 and NATIVE23_STATUSES.count("REJECTED")==1,"Native23 ten accepted and one rejected originals")
    require(native23_batch["uninvoked"]==NATIVE23_UNINVOKED and len(NATIVE23_UNINVOKED)==2,"Exact native23 uninvoked dependents")
    require([x["source"]["git_blob"] for x in native23_batch["blocked"]]==NATIVE23_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native23_batch["blocked"]),"Native23 blocked sources never entered")
    require(sorted(x["path"] for x in native23_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE23_CONSUMPTION_PATHS and len(NATIVE23_CONSUMPTION_PATHS)==11,"Exact native23 source-consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native23_batch["results"] if x["status"]=="PASS")==47,"Native23 accepted audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native23_batch["results"]),"One native23 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native23_batch["results"]),"No native23 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE23_ORIGINAL_BATCH.json").write_bytes(native23_raw)
    native22_log=get_blob(NATIVE22_LOG_PIN)
    native22_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native22_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native22_metadata),"Native22 reached the original batch outcome")
    native22_batch_meta=[x for x in native22_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native22_batch_meta)==1,"Unique original native22 batch")
    native22_raw=get_blob({"git_blob":"1fd71c4aab06ef0bd872ffd45a0ccb022e829ef4","bytes":30068,"sha256":"a08390e0721f31695f22da078f8499aa846407e474e9b9483a817e71402b79f7"})
    check(native22_raw,native22_batch_meta[0],"Native22 original log/batch binding")
    native22_batch=json.loads(native22_raw)
    require(native22_batch["selected_source_count"]==14 and native22_batch["accepted_provider_invocations"]==0 and native22_batch["automatic_reentry_allowed"] is False,"Exact native22 once-only scope")
    require([x["source"]["git_blob"] for x in native22_batch["results"]]==NATIVE22_CONSUMED,"Complete native22 consumed identities")
    require([x["status"] for x in native22_batch["results"]]==NATIVE22_STATUSES,"Exact native22 original outcomes")
    require(len(native22_batch["results"])==11 and NATIVE22_STATUSES.count("PASS")==7 and NATIVE22_STATUSES.count("REJECTED")==4,"Native22 seven accepted and four rejected originals")
    require(native22_batch["uninvoked"]==NATIVE22_UNINVOKED and len(NATIVE22_UNINVOKED)==3,"Exact native22 uninvoked dependents")
    require([x["source"]["git_blob"] for x in native22_batch["blocked"]]==NATIVE22_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native22_batch["blocked"]),"Native22 blocked sources never entered")
    require(sorted(x["path"] for x in native22_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE22_CONSUMPTION_PATHS and len(NATIVE22_CONSUMPTION_PATHS)==11,"Exact native22 source-consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native22_batch["results"] if x["status"]=="PASS")==31,"Native22 accepted audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native22_batch["results"]),"One native22 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native22_batch["results"]),"No native22 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE22_ORIGINAL_BATCH.json").write_bytes(native22_raw)
    native21_log=get_blob(NATIVE21_LOG_PIN)
    native21_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native21_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native21_metadata),"Native21 reached the original batch outcome")
    native21_batch_meta=[x for x in native21_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native21_batch_meta)==1,"Unique original native21 batch")
    native21_raw=get_blob({"git_blob":"90342cdf5a5e2b25d383d019e65e17b9d9d9bd28","bytes":8808,"sha256":"d8cb16a3c509bfd88c696d2c2f67149a91ff1df1bf12af80c0c9a25e79033712"})
    check(native21_raw,native21_batch_meta[0],"Native21 original log/batch binding")
    native21_batch=json.loads(native21_raw)
    require(native21_batch["selected_source_count"]==9 and native21_batch["accepted_provider_invocations"]==0 and native21_batch["automatic_reentry_allowed"] is False,"Exact native21 once-only scope")
    require([x["source"]["git_blob"] for x in native21_batch["results"]]==NATIVE21_CONSUMED,"Complete native21 consumed identities")
    require([x["status"] for x in native21_batch["results"]]==NATIVE21_STATUSES,"Exact native21 original outcomes")
    require(len(native21_batch["results"])==4 and NATIVE21_STATUSES.count("PASS")==1 and NATIVE21_STATUSES.count("REJECTED")==3,"Native21 one accepted and three rejected originals")
    require(native21_batch["uninvoked"]==NATIVE21_UNINVOKED and len(NATIVE21_UNINVOKED)==5,"Exact native21 uninvoked dependents")
    require([x["source"]["git_blob"] for x in native21_batch["blocked"]]==NATIVE21_UNINVOKED and
            all(x["status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" and x["original_invocations"]==0 for x in native21_batch["blocked"]),"Native21 blocked sources never entered")
    require(sorted(x["path"] for x in native21_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE21_CONSUMPTION_PATHS and len(NATIVE21_CONSUMPTION_PATHS)==4,"Exact native21 source-consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native21_batch["results"] if x["status"]=="PASS")==3,"Native21 accepted audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native21_batch["results"]),"One native21 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native21_batch["results"]),"No native21 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE21_ORIGINAL_BATCH.json").write_bytes(native21_raw)
    native20_log=get_blob(NATIVE20_LOG_PIN)
    native20_lines=native20_log.decode("utf-8").splitlines()
    native20_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native20_lines if "P196_CLOUD_FILE " in line]
    native20_chunks=[json.loads(line.split("P196_CLOUD_CHUNK ",1)[1]) for line in native20_lines if "P196_CLOUD_CHUNK " in line]
    require(sorted(x["path"] for x in native20_metadata)==["CONTROLLER_FAILURE.json","transport/event_000001.json"],"Exact native20 two-file pre-entry outcome")
    require(not any(x["path"].endswith("SOURCE_CONSUMED.json") for x in native20_metadata) and
            not any(x["path"]=="BATCH_RECEIPT.json" for x in native20_metadata),"Native20 consumed no source and entered no batch")
    import zlib
    native20_failure_chunks=[x for x in native20_chunks if x["path"]=="CONTROLLER_FAILURE.json"]
    require(len(native20_failure_chunks)==1 and native20_failure_chunks[0]["index"]==0,"Unique native20 original failure chunk")
    native20_failure_raw=zlib.decompress(base64.b64decode(native20_failure_chunks[0]["data"],validate=True))
    native20_failure_meta=[x for x in native20_metadata if x["path"]=="CONTROLLER_FAILURE.json"][0]
    check(native20_failure_raw,native20_failure_meta,"Native20 original failure")
    require(blobsha(native20_failure_raw)=="74e8d408352063a00c0c622a6b1e1c8cd466de2b","Native20 failure Git identity")
    native20_failure=json.loads(native20_failure_raw)
    require(native20_failure.get("error_type")=="HTTPError" and native20_failure.get("consumed_sources")==[] and
            native20_failure.get("automatic_retry_allowed") is False,"Exact native20 zero-consumption HTTP outcome")
    require(any(x.get("function")=="guard" for x in native20_failure["frames"]) and
            not any(x.get("function") in ("restore","invoke") for x in native20_failure["frames"]),"Native20 failed in guard before restoration")
    native20_event_chunks=[x for x in native20_chunks if x["path"]=="transport/event_000001.json"]
    require(len(native20_event_chunks)==1 and native20_event_chunks[0]["index"]==0,"Unique native20 original transport chunk")
    native20_event_raw=zlib.decompress(base64.b64decode(native20_event_chunks[0]["data"],validate=True))
    native20_event_meta=[x for x in native20_metadata if x["path"]=="transport/event_000001.json"][0]
    check(native20_event_raw,native20_event_meta,"Native20 original transport")
    require(blobsha(native20_event_raw)=="e77f07da14f13fa0323c76cd76299cdd79620258","Native20 transport Git identity")
    native20_event=json.loads(native20_event_raw)
    require(native20_event.get("kind")=="HTTP_ERROR" and native20_event.get("http_status")==403 and
            native20_event.get("rate_limit_remaining")=="0" and native20_event.get("rate_limit_resource")=="core" and
            native20_event.get("rate_limit_reset")=="1798535764" and native20_event.get("automatic_retry") is False and
            native20_event.get("host")=="api.github.com" and
            native20_event.get("path")=="/repos/"+REPO+"/actions/workflows/"+WORKFLOW+"/runs","Exact native20 observed core-limit outcome")
    (OUT/"PREVIOUS_NATIVE20_PREENTRY_FAILURE.json").write_bytes(native20_failure_raw)
    (OUT/"PREVIOUS_NATIVE20_TRANSPORT_EVENT.json").write_bytes(native20_event_raw)
    require(isinstance(NATIVE19_LOG_PIN,dict) and
            all(isinstance(x,list) for x in (NATIVE19_CONSUMED,NATIVE19_STATUSES,
                NATIVE19_UNINVOKED,NATIVE19_CONSUMPTION_PATHS)),
            "Root must bind the exact native19 original evidence")
    native19_log=get_blob(NATIVE19_LOG_PIN)
    native19_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native19_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native19_metadata),"Native19 reached the original batch outcome")
    native19_batch_meta=[x for x in native19_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native19_batch_meta)==1,"Unique original native19 batch")
    native19_raw=get_blob({"git_blob":"6b14be9427a4ace74eb5dcd0bb5905b98c780a75","bytes":47532,"sha256":"b8e211b303a7d90b3ee8081205a2e6b166bbd40f98d87b48c09f452541fba367"})
    check(native19_raw,native19_batch_meta[0],"Native19 original log/batch binding")
    native19_batch=json.loads(native19_raw)
    require(native19_batch["selected_source_count"]==15 and native19_batch["accepted_provider_invocations"]==0 and native19_batch["automatic_reentry_allowed"] is False,"Exact native19 once-only scope")
    require([x["source"]["git_blob"] for x in native19_batch["results"]]==NATIVE19_CONSUMED,"Complete native19 consumed identities")
    require([x["status"] for x in native19_batch["results"]]==NATIVE19_STATUSES,"Exact native19 original outcomes")
    require(len(native19_batch["results"])==15 and NATIVE19_STATUSES.count("PASS")==14 and NATIVE19_STATUSES.count("REJECTED")==1,"Native19 fourteen accepted and one rejected original")
    require(native19_batch["uninvoked"]==NATIVE19_UNINVOKED==[] and native19_batch["blocked"]==[],"Native19 no uninvoked or blocked sources")
    require(sorted(x["path"] for x in native19_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE19_CONSUMPTION_PATHS and len(NATIVE19_CONSUMPTION_PATHS)==15,"Exact native19 source-consumption records")
    require(sum(len(x.get("printed_axioms",[])) for x in native19_batch["results"] if x["status"]=="PASS")==52,"Native19 accepted audit count")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native19_batch["results"]),"One native19 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native19_batch["results"]),"No native19 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE19_ORIGINAL_BATCH.json").write_bytes(native19_raw)
    require(isinstance(NATIVE18_LOG_PIN,dict) and
            all(isinstance(x,list) for x in (NATIVE18_CONSUMED,NATIVE18_STATUSES,
                NATIVE18_UNINVOKED,NATIVE18_CONSUMPTION_PATHS)),
            "Root must bind the exact native18 original evidence")
    native18_log=get_blob(NATIVE18_LOG_PIN)
    native18_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native18_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native18_metadata),"Native18 reached the original batch outcome")
    native18_batch_meta=[x for x in native18_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native18_batch_meta)==1,"Unique original native18 batch")
    native18_raw=get_blob({"git_blob":"23a5f51cce9ae3675f4533264ba81fa82693c05b","bytes":20802,"sha256":"0a496fc94e99d2003adf537253ac4417bb1b1bb4148705b772c2f377e9c7f0bb"})
    check(native18_raw,native18_batch_meta[0],"Native18 original log/batch binding")
    native18_batch=json.loads(native18_raw)
    require(native18_batch["selected_source_count"]==11 and native18_batch["accepted_provider_invocations"]==0 and native18_batch["automatic_reentry_allowed"] is False,"Exact native18 once-only scope")
    require([x["source"]["git_blob"] for x in native18_batch["results"]]==NATIVE18_CONSUMED,"Complete native18 consumed identities")
    require([x["status"] for x in native18_batch["results"]]==NATIVE18_STATUSES,"Exact native18 original outcomes")
    require(len(native18_batch["results"])==8 and NATIVE18_STATUSES.count("PASS")==4 and NATIVE18_STATUSES.count("REJECTED")==4,"Native18 four accepted and four rejected originals")
    require(native18_batch["uninvoked"]==NATIVE18_UNINVOKED and len(NATIVE18_UNINVOKED)==3,"Exact native18 uninvoked dependents")
    require(sorted(x["path"] for x in native18_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE18_CONSUMPTION_PATHS and len(NATIVE18_CONSUMPTION_PATHS)==8,"Exact native18 source-consumption records")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native18_batch["results"]),"One native18 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native18_batch["results"]),"No native18 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE18_ORIGINAL_BATCH.json").write_bytes(native18_raw)
    require(isinstance(NATIVE17_LOG_PIN,dict) and
            all(isinstance(x,list) for x in (NATIVE17_CONSUMED,NATIVE17_STATUSES,
                NATIVE17_UNINVOKED,NATIVE17_CONSUMPTION_PATHS)),
            "Root must bind the exact native17 original evidence")
    native17_log=get_blob(NATIVE17_LOG_PIN)
    native17_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native17_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native17_metadata),"Native17 reached the original batch outcome")
    native17_batch_meta=[x for x in native17_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native17_batch_meta)==1,"Unique original native17 batch")
    native17_raw=get_blob({"git_blob":"0326eb1646c50546fb4524eb86b22df8557c48a3","bytes":46012,"sha256":"8815f59cb2bbddd70eb32bc56c9c655038615c279752610ebd84c09f4fbe7351"})
    check(native17_raw,native17_batch_meta[0],"Native17 original log/batch binding")
    native17_batch=json.loads(native17_raw)
    require(native17_batch["selected_source_count"]==18 and native17_batch["accepted_provider_invocations"]==0 and native17_batch["automatic_reentry_allowed"] is False,"Exact native17 once-only scope")
    require([x["source"]["git_blob"] for x in native17_batch["results"]]==NATIVE17_CONSUMED,"Complete native17 consumed identities")
    require([x["status"] for x in native17_batch["results"]]==NATIVE17_STATUSES,"Exact native17 original outcomes")
    require(len(native17_batch["results"])==16 and NATIVE17_STATUSES.count("PASS")==14 and NATIVE17_STATUSES.count("REJECTED")==2,"Native17 fourteen accepted and two rejected originals")
    require(native17_batch["uninvoked"]==NATIVE17_UNINVOKED and len(NATIVE17_UNINVOKED)==2,"Exact native17 uninvoked dependents")
    require(sorted(x["path"] for x in native17_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE17_CONSUMPTION_PATHS and len(NATIVE17_CONSUMPTION_PATHS)==16,"Exact native17 source-consumption records")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native17_batch["results"]),"One native17 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native17_batch["results"]),"No native17 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE17_ORIGINAL_BATCH.json").write_bytes(native17_raw)
    require(isinstance(NATIVE16_LOG_PIN,dict) and
            all(isinstance(x,list) for x in (NATIVE16_CONSUMED,NATIVE16_STATUSES,
                NATIVE16_UNINVOKED,NATIVE16_CONSUMPTION_PATHS)),
            "Root must bind the exact native16 original evidence")
    native16_log=get_blob(NATIVE16_LOG_PIN)
    native16_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native16_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native16_metadata),"Native16 reached the original batch outcome")
    native16_batch_meta=[x for x in native16_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native16_batch_meta)==1,"Unique original native16 batch")
    native16_raw=get_blob({"git_blob":"8d3d7aa67752d80f605f6eeb833f6682b884eb7c","bytes":46576,"sha256":"b793ec3c68ca2ecf3550486c73d4966157cee7625813cbfb31eb36a9f55b535b"})
    check(native16_raw,native16_batch_meta[0],"Native16 original log/batch binding")
    native16_batch=json.loads(native16_raw)
    require(native16_batch["selected_source_count"]==20 and native16_batch["accepted_provider_invocations"]==0 and native16_batch["automatic_reentry_allowed"] is False,"Exact native16 once-only scope")
    require([x["source"]["git_blob"] for x in native16_batch["results"]]==NATIVE16_CONSUMED,"Complete native16 consumed identities")
    require([x["status"] for x in native16_batch["results"]]==NATIVE16_STATUSES,"Exact native16 original outcomes")
    require(len(native16_batch["results"])==14 and NATIVE16_STATUSES.count("PASS")==9 and NATIVE16_STATUSES.count("REJECTED")==5,"Native16 nine accepted and five rejected originals")
    require(native16_batch["uninvoked"]==NATIVE16_UNINVOKED and len(NATIVE16_UNINVOKED)==6,"Exact native16 uninvoked dependents")
    require(sorted(x["path"] for x in native16_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE16_CONSUMPTION_PATHS and len(NATIVE16_CONSUMPTION_PATHS)==14,"Exact native16 source-consumption records")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native16_batch["results"]),"One native16 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native16_batch["results"]),"No native16 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE16_ORIGINAL_BATCH.json").write_bytes(native16_raw)
    require(isinstance(NATIVE15_LOG_PIN,dict) and
            all(isinstance(x,list) for x in (NATIVE15_CONSUMED,NATIVE15_STATUSES,
                NATIVE15_UNINVOKED,NATIVE15_CONSUMPTION_PATHS)),
            "Root must bind the exact native15 original evidence")
    native15_log=get_blob(NATIVE15_LOG_PIN)
    native15_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native15_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native15_metadata),"Native15 reached the original batch outcome")
    native15_batch_meta=[x for x in native15_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native15_batch_meta)==1,"Unique original native15 batch")
    native15_raw=get_blob({"git_blob":"c78f4392d814bdfa17a7801a3b6980b13ce738fd","bytes":29471,"sha256":"4ea41880bc39a5305c64a4c9768e1cd0fa54952236af5ab5c7675ab534296ef3"})
    check(native15_raw,native15_batch_meta[0],"Native15 original log/batch binding")
    native15_batch=json.loads(native15_raw)
    require(native15_batch["selected_source_count"]==21 and native15_batch["accepted_provider_invocations"]==0 and native15_batch["automatic_reentry_allowed"] is False,"Exact native15 once-only scope")
    require([x["source"]["git_blob"] for x in native15_batch["results"]]==NATIVE15_CONSUMED,"Complete native15 consumed identities")
    require([x["status"] for x in native15_batch["results"]]==NATIVE15_STATUSES,"Exact native15 original outcomes")
    require(len(native15_batch["results"])==10 and NATIVE15_STATUSES.count("PASS")==6 and NATIVE15_STATUSES.count("REJECTED")==4,"Native15 six accepted and four rejected originals")
    require(native15_batch["uninvoked"]==NATIVE15_UNINVOKED and len(NATIVE15_UNINVOKED)==11,"Exact native15 uninvoked dependents")
    require(sorted(x["path"] for x in native15_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==NATIVE15_CONSUMPTION_PATHS and len(NATIVE15_CONSUMPTION_PATHS)==10,"Exact native15 source-consumption records")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native15_batch["results"]),"One native15 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native15_batch["results"]),"No native15 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE15_ORIGINAL_BATCH.json").write_bytes(native15_raw)
    native14_log=get_blob({"git_blob":"12675f220216dfc3cd73e043fe2e1a34c9305ae2","bytes":3751953,"sha256":"ca8d5e3362f1b1bb7bc5a8b5a99792ec8d5692eabf38d4d61ec7a2dfc24a634b"})
    native14_metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in native14_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"]=="CONTROLLER_FAILURE.json" for x in native14_metadata),"Native14 reached the original batch outcome")
    native14_batch_meta=[x for x in native14_metadata if x["path"]=="BATCH_RECEIPT.json"]
    require(len(native14_batch_meta)==1,"Unique original native14 batch")
    native14_raw=get_blob({"git_blob":"df458692c3a33a6bae4bdd70961198e4d2abbdaf","bytes":46548,"sha256":"3a34795a2aff2f7958ab305e80ca58d6ccd000c15ff7b042798d842000b4c19b"})
    check(native14_raw,native14_batch_meta[0],"Native14 original log/batch binding")
    native14_batch=json.loads(native14_raw)
    require(native14_batch["selected_source_count"]==34 and native14_batch["accepted_provider_invocations"]==0 and native14_batch["automatic_reentry_allowed"] is False,"Exact native14 once-only scope")
    require([x["source"]["git_blob"] for x in native14_batch["results"]]==["10caac69378faf42a25d5a71b788ecd0259f0246","6a58b277b8249a46848c84d29a76b27c4b56a218","d48f058c819cfa1d3e1686eb9f9a00ec4f408c83","aa7029e7c432e6a60ab098bacdd189ad00266a7e","d3c496104071e293f6507dbb5e8fe9a7f60751f1","f9cebfe1e0952169297f178220f3ce8073e4ad6d","128817532e613956ef439cf537da81a374d91716","5cdc6a02e4038badab9a94451be2aca10a75884c","0ec7021c8e536ce039b6b061fab9dc3aacf30b15","9e90419edadb0521195195057cfd9af12ede9a65","4b8688840ae126599860f38511b2625802ff9c24","313a6df332563ad7a3a2eb38cd328c4dc353a535","afbb4772f0dc761430e1cb172f6a5e0113e92c69","617764b29d17a64fd11dcae11f87a9cae45af7ac","18ac2d7c64a770e6f7a2e97e020c68881a1aea2c","4aaf49eca50883e59b34827950865495081b7af9","9f614601198304a94a40640b8d97d49111906322"],"Complete native14 consumed identities")
    require([x["status"] for x in native14_batch["results"]]==["PASS","PASS","PASS","PASS","REJECTED","REJECTED","PASS","REJECTED","PASS","REJECTED","REJECTED","REJECTED","PASS","PASS","PASS","PASS","REJECTED"],"Exact native14 original outcomes")
    require(native14_batch["uninvoked"]==["4a667458a3c9ba7ba8077672fdb5eaf63a5d3893","1cd27727e5262c5febde08b63f1884ab02f63355","9e1cf1bf6a4c71c4f06f8abe9590c01aaa4bb894","9004027f1b8ad78be75fc46b6a38f4ac13f04397","e4eb622e03a3dd30e4ac896fff268567e5810b3e","8d7bbd4ec21ba47435ae28c8c67a8eac86f4022a","3cc1504ddd27f6c6d02bc6ff8ba150fa976900d1","e766d0971255a234413fdb5f81155f44ac625be9","af6b33b69ae1a7210d94ab27b6be3042ea233e78","01cb7534ce901ef4b6a93b51f0225d657a89432a","509fa8126bf0bb2f9c8de6d9c34ee961de347b13","178174638ec2db50a95bd6bcb9489af88bc70788","831e890675ef92f42aa72c0db3badec7d3415990","8754c2af6f45f683cfbf74c7938937166aa14bc7","6b9dbeecffb452f2a7d0fb1314768e0815e60f63","66e8b662f6cbe165d4bf8dc59929ce2d73c5e1f2","a86a0f34fab41a0a0a34beb88dedb5cff11ec1ad"],"Exact native14 uninvoked dependents")
    require(sorted(x["path"] for x in native14_metadata if x["path"].endswith("/SOURCE_CONSUMED.json"))==["source_0/SOURCE_CONSUMED.json","source_1/SOURCE_CONSUMED.json","source_12/SOURCE_CONSUMED.json","source_13/SOURCE_CONSUMED.json","source_15/SOURCE_CONSUMED.json","source_17/SOURCE_CONSUMED.json","source_19/SOURCE_CONSUMED.json","source_2/SOURCE_CONSUMED.json","source_24/SOURCE_CONSUMED.json","source_26/SOURCE_CONSUMED.json","source_3/SOURCE_CONSUMED.json","source_4/SOURCE_CONSUMED.json","source_5/SOURCE_CONSUMED.json","source_6/SOURCE_CONSUMED.json","source_7/SOURCE_CONSUMED.json","source_8/SOURCE_CONSUMED.json","source_9/SOURCE_CONSUMED.json"],"Exact native14 source-consumption records")
    require(all(x["original_invocations"]==1 and x["accepted_provider_invocations"]==0 for x in native14_batch["results"]),"One native14 original per consumed source")
    require(all(x["source"]["git_blob"] not in TARGETS for x in native14_batch["results"]),"No native14 consumed source repeated")
    (OUT/"PREVIOUS_NATIVE14_ORIGINAL_BATCH.json").write_bytes(native14_raw)
    # Retain the exact native13/native12 pre-entry records and the native11 consumption barrier.
    previous_log=get_blob({"git_blob":"f385a8b577aee10e56ea1f39ab63c85d2321ca0a","bytes":21885,"sha256":"2a7525cf2301d7e5a712ccd11896b9febab49a75b6c344e06834c6952a4feecf"})
    require(blobsha(previous_log)=="f385a8b577aee10e56ea1f39ab63c85d2321ca0a","Previous original log identity")
    import zlib
    records=[json.loads(line.split("P196_CLOUD_CHUNK ",1)[1]) for line in previous_log.decode("utf-8").splitlines() if "P196_CLOUD_CHUNK " in line]
    metadata=[json.loads(line.split("P196_CLOUD_FILE ",1)[1]) for line in previous_log.decode("utf-8").splitlines() if "P196_CLOUD_FILE " in line]
    require(not any(x["path"].endswith("SOURCE_CONSUMED.json") for x in metadata),"No prior target consumption")
    require(not any(x["path"]=="BATCH_RECEIPT.json" for x in metadata),"Prior batch never entered")
    failure_chunks=[r for r in records if r["path"]=="CONTROLLER_FAILURE.json"]
    require(len(failure_chunks)==1 and failure_chunks[0]["index"]==0,"Original pre-entry failure record")
    failure_raw=zlib.decompress(base64.b64decode(failure_chunks[0]["data"],validate=True))
    require(blobsha(failure_raw)=="19e9dd183350d2316e06342b2d8929c167768b9d","Pre-entry failure identity")
    failure=json.loads(failure_raw)
    require(failure.get("error_type")=="HTTPError" and failure.get("consumed_sources")==[],"Exact zero-consumption transport outcome")
    require(any(x.get("function")=="guard" for x in failure["frames"]) and
            not any(x.get("function") in ("restore","invoke") for x in failure["frames"]),"Failure in guard before restoration")
    (OUT/"PREVIOUS_PREENTRY_FAILURE.json").write_bytes(failure_raw)
    event_chunks=[r for r in records if r["path"]=="transport/event_000001.json"]
    require(len(event_chunks)==1 and event_chunks[0]["index"]==0,"Original transport event")
    event_raw=zlib.decompress(base64.b64decode(event_chunks[0]["data"],validate=True))
    require(blobsha(event_raw)=="2284f0c9c5256c459d71809df63bb7a7a6225322","Original transport event identity")
    event=json.loads(event_raw)
    require(event.get("kind")=="HTTP_ERROR" and event.get("http_status")==403 and
            event.get("rate_limit_remaining")=="0" and event.get("rate_limit_resource")=="core" and
            event.get("rate_limit_reset")=="1798528167" and event.get("automatic_retry") is False and
            event.get("host")=="api.github.com" and
            event.get("path")=="/repos/"+REPO+"/actions/workflows/"+WORKFLOW+"/runs","Exact observed core-limit outcome")
    (OUT/"PREVIOUS_TRANSPORT_EVENT.json").write_bytes(event_raw)
    native12_raw=get_blob({"git_blob":"47fb8b941e4b2ccefe082b16afea0407a6de425d","bytes":1190,"sha256":"576c2df5b07dcb8f7bf0ab66b7de7c43686699ff44a818a2d29cd3dd41b4f1c0"})
    native12_failure=json.loads(native12_raw)
    require(native12_failure.get("error_type")=="HTTPError" and native12_failure.get("consumed_sources")==[] and
            any(x.get("function")=="restore" for x in native12_failure["frames"]),"Preserved native12 zero-consumption history")
    (OUT/"PREVIOUS_NATIVE12_PREENTRY_FAILURE.json").write_bytes(native12_raw)
    batch_raw=get_blob({"git_blob":"527612aaace998e37864a4300673a0f06a3b6a15","bytes":51217,"sha256":"61e87d41bb3c24f4eb4f5e49906c66d971a5a9c395a007b322f6ff7dab80afab"})
    require(blobsha(batch_raw)=="527612aaace998e37864a4300673a0f06a3b6a15","Native11 receipt identity")
    batch=json.loads(batch_raw)
    require(batch["uninvoked"]==["d3c496104071e293f6507dbb5e8fe9a7f60751f1","f9cebfe1e0952169297f178220f3ce8073e4ad6d","128817532e613956ef439cf537da81a374d91716","7db90c951b13592a07ff355a966216622f9eccc8","5cdc6a02e4038badab9a94451be2aca10a75884c"],"Exact uninvoked dependents")
    require([x["source"]["git_blob"] for x in batch["results"]]==["1c87d19b12e8433c3044ee6134d0be0dbf3f3685","92472b0329a8a82676084a74b87c17729d65a429","3d3184b4bf4ff50ce42ac4a9305a9e22929aad61","cf601d6ad9126c0fec535c2ac561de03def6b670","1e246c36715cf1f9565ea056e01339be923e28f2","4d211b10bf2af9861f8bfb585dcc2a9460927b08","9edf9ec624873492785150c9c64ee54c8ea1abe3","bc5d0ece3bd78805b755a918eac63305102119cc","2201b8aa6fb71e5ec9f1a1b0bee9bbc6b8eba1e8","27b6a3184e74565a4f022ce70f8ad77856b4f0ad","e01c0cae35336e7b737a96cb6dd94232ac19f8cb","d433a8e0f37bb8f3c080a92cf919f1172cd95628","182d22e5323e1484f35dbf0feafd7312f372c759","85ea286cf243e25e466e3dc5fbce6201653545dd","2f9f893612e5ccc6951dcaf78b5241464db5a6a5","3c8a1b31fed03ab3c65e81bf87666b4b449fc24d","6550f68226cbd0ecf620925a2e0eea4175e886fb"],"Complete consumed identities")
    require([x["status"] for x in batch["results"]]==["PASS","PASS","PASS","PASS","REJECTED","PASS","PASS","PASS","PASS","REJECTED","PASS","PASS","PASS","REJECTED","PASS","PASS","REJECTED"],"Exact original outcomes")
    require(all(x["source"]["git_blob"] not in TARGETS for x in batch["results"]),"No consumed source repeated")
    (OUT/"PREVIOUS_ORIGINAL_BATCH.json").write_bytes(batch_raw)
    save(OUT/"AUTHORIZATION.json",{"owner":"/root","targets":TARGETS,"head":head,
        "plan_parent":activation["expected_plan_parent"],"run_id":os.environ["GITHUB_RUN_ID"],
        "manifest_sha256":sha(raw),"accepted_provider_invocations":0})

def install_runtime(m):
    r=m["runtime"];archive=OUT.parent/("native311-runtime-"+os.environ["GITHUB_RUN_ID"]+".tar.zst")
    dest=OUT.parent/("native311-runtime-"+os.environ["GITHUB_RUN_ID"])
    require(shutil.which("zstd") and sys.version_info>=(3,12),"zstd and Python3.12 required")
    require(shutil.disk_usage(OUT.parent).free>=3*1024**3,"Runner storage")
    download(r["official_url"],archive,r["archive"]);dest.mkdir(exist_ok=False)
    p=subprocess.Popen(["zstd","-d","-q","-c",str(archive)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=p.stdout,mode="r|") as tf: tf.extractall(dest,filter="data")
    finally: p.stdout.close()
    require(p.wait()==0,"Runtime decompression")
    lean=dest/"lean-4.19.0-linux/bin/lean"
    check(lean.read_bytes(),r["executable"],"Official executable")
    save(OUT/"RUNTIME.json",{"archive":r["archive"],"executable":r["executable"],
        "hydration_receipt":r["hydration_pin"],"version_from_original":r["version"],
        "version_probe_invocations":0})
    return lean
def official_sdk_modules(lean,m):
    runtime_root=lean.parent.parent
    rows=[]
    for name in OFFICIAL_SDK_MODULES:
        relative="lib/lean/"+name+".olean"
        path=runtime_root/relative
        require(path.is_file() and path.resolve().is_relative_to(runtime_root.resolve()),"Pinned official SDK module exists")
        data=path.read_bytes()
        require(len(data)>0,"Nonempty official SDK module")
        rows.append({"module":name,"runtime_relative_path":relative,
                     "object":{"bytes":len(data),"sha256":sha(data),"git_blob":blobsha(data)}})
    save(OUT/"OFFICIAL_SDK_IMPORTS.json",
         {"status":"PINNED_OFFICIAL_RUNTIME_MODULES","runtime_archive":m["runtime"]["archive"],
          "executable":m["runtime"]["executable"],"modules":rows,
          "authentication":"Exact members of the checksum-verified official runtime archive",
          "compiler_invocations":0,"kernel_replays":0})
    return set(OFFICIAL_SDK_MODULES)

def legacy_objects(m):
    a=m["partial_artifact"]
    meta=api(API+"/actions/runs/"+str(a["run_id"])+"/artifacts?per_page=100")
    found=[x for x in meta["artifacts"] if x["id"]==a["artifact_id"]]
    require(len(found)==1 and not found[0]["expired"],"Original artifact unavailable")
    require(found[0]["size_in_bytes"]==a["zip"]["bytes"],"Artifact metadata size")
    require(found[0]["digest"]=="sha256:"+a["zip"]["sha256"],"Artifact digest")
    outer=OUT.parent/("native311-partial-"+os.environ["GITHUB_RUN_ID"]+".zip")
    download(API+"/actions/artifacts/"+str(a["artifact_id"])+"/zip",outer,a["zip"],True)
    inner=outer.with_suffix(".tar.zst")
    with zipfile.ZipFile(outer) as zf:
        names=[x for x in zf.infolist() if Path(x.filename).name==a["inner_name"]]
        require(len(names)==1,"Unique inner archive")
        with zf.open(names[0]) as src,inner.open("xb") as dst: shutil.copyfileobj(src,dst)
    check(inner.read_bytes(),a["inner"],"Partial inner archive")
    wanted={r["provider"]["member"]:r for r in m["providers"] if r["provider"]["kind"]=="original_partial_archive_member"}
    objects={};p=subprocess.Popen(["zstd","-d","-q","-c",str(inner)],stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=p.stdout,mode="r|") as tf:
            for member in tf:
                if member.name not in wanted: continue
                row=wanted[member.name]
                require(member.isfile() and member.size==row["object"]["bytes"],"Original member")
                require(row["module"] not in objects,"Duplicate member")
                with tf.extractfile(member) as f: data=f.read(row["object"]["bytes"]+1)
                objects[row["module"]]=check(data,row["object"],row["module"])
    finally: p.stdout.close()
    require(p.wait()==0 and len(objects)==len(wanted),"Missing original object")
    return objects
def strings(x):
    if isinstance(x,str): yield x
    elif isinstance(x,list):
        for v in x: yield from strings(v)
    elif isinstance(x,dict):
        for v in x.values(): yield from strings(v)
def gzip_object(row):
    p = row["provider"]
    pieces = []
    offset = 0
    for item in p["parts"]:
        require(item["index"] == len(pieces) and item["offset"] == offset,
                "Gzip part order")
        carrier = json.loads(get_blob(item["carrier"]))
        if "payload_key" in item:
            key = item["payload_key"]
            require(key in ("content", "data", "canonical_content"),
                    "Pinned gzip payload key")
            require(isinstance(carrier.get(key), str), "Gzip payload type")
            candidates = [carrier[key]]
        else:
            candidates = strings(carrier)
        matches = []
        for value in candidates:
            if len(value) < item["part"]["bytes"]:
                continue
            try:
                data = base64.b64decode("".join(value.split()), validate=True)
            except ValueError:
                continue
            if len(data) == item["part"]["bytes"] and sha(data) == item["part"]["sha256"]:
                matches.append(data)
        require(len(matches) == 1, "Unique authenticated gzip payload")
        pieces.append(check(matches[0], item["part"], "Gzip part"))
        offset += len(matches[0])
    compressed = check(b"".join(pieces), p["compressed"], "Gzip object")
    return check(gzip.decompress(compressed), row["object"], row["module"])


def zlib_object(row):
    import zlib
    p=row["provider"]
    encoded=b"".join(get_blob(x).strip() for x in p["parts"])
    compressed=check(base64.b64decode(encoded,validate=True),p["compressed"],"Zlib object")
    return check(zlib.decompress(compressed),row["object"],row["module"])
def imports_of(source):
    return [w for line in source.decode("utf-8").splitlines() if line.startswith("import ") for w in line[7:].split()]
def accepted_receipt_record(row, document):
    p = row["provider"]
    mode = p.get("receipt_mode", "native")
    record = document
    if mode == "hosted_subject":
        subjects = document.get("subjects")
        require(isinstance(subjects, list), "Hosted subject list")
        matches = [x for x in subjects
                   if isinstance(x, dict) and x.get("module") == row["module"]]
        require(len(matches) == 1, "Unique original hosted subject")
        record = matches[0]
        require(record.get("status") == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                "Hosted subject rejected")
        execution = record.get("execution")
        require(isinstance(execution, dict) and execution.get("returncode") == 0,
                "Hosted subject process")
    elif mode == "hosted_envelope":
        execution = record.get("execution")
        require(isinstance(execution, dict) and execution.get("returncode") == 0,
                "Hosted envelope process")
        require(record.get("encoding") == "gzip+base64", "Hosted envelope schema")
        require(record.get("module") == row["module"], "Hosted envelope module")
    else:
        require(mode == "native", "Known original receipt mode")
        require(record.get("status") == "PASS", "Provider original rejected")
    require(record.get("module") == row["module"], "Provider receipt module")
    if "source_git_blob" in record:
        source_blob = record["source_git_blob"]
    else:
        source_record = record.get("source")
        require(isinstance(source_record, dict), "Original source metadata type")
        source_blob = source_record.get("git_blob")
    require(source_blob == row["source"]["git_blob"], "Provider original source")
    if "candidate_object" in record:
        require(record.get("adoptable_object") is True, "Candidate object not adopted")
        object_record = record["candidate_object"]
        require(isinstance(object_record, dict), "Candidate object metadata type")
        object_sha = object_record.get("sha256")
        object_bytes = object_record.get("bytes")
    elif "object_sha256" in record:
        object_sha = record["object_sha256"]
        object_bytes = record.get("object_bytes")
    else:
        object_record = record.get("original_object") if mode == "hosted_envelope" else record.get("object")
        require(isinstance(object_record, dict), "Original object metadata type")
        object_sha = object_record.get("sha256")
        object_bytes = object_record.get("bytes")
    if p.get("adoptable_object_required"):
        require(record.get("adoptable_object") is True, "Explicit original adoption")
    require(object_sha == row["object"]["sha256"] and
            object_bytes == row["object"]["bytes"], "Provider raw object identity")
    return record


def restore(m):
    dest = OUT.parent / ("actual-provider-imports-" + os.environ["GITHUB_RUN_ID"])
    dest.mkdir(exist_ok=False)
    old = legacy_objects(m)
    names = {r["module"] for r in m["providers"]}
    require(len(names) == len(m["providers"]) == m["provider_count"],
            "Exact pinned provider count")
    rows = []
    for row in m["providers"]:
        require(imports_of(get_blob(row["source"])) == row["imports"],
                "Accepted source import graph")
        require(all(n in OFFICIAL_SDK_MODULES or n in names for n in row["imports"]),
                "Complete accepted import cone")
        require(row["destination"] == row["module"].replace(".", "/") + ".olean",
                "Canonical module destination")
        p = row["provider"]
        kind = p["kind"]
        if kind == "original_partial_archive_member":
            data = old[row["module"]]
        elif kind == "retained_gzip_carriers":
            data = gzip_object(row)
        elif kind == "retained_zlib_base64_chunks":
            data = zlib_object(row)
        elif kind == "direct_authenticated_git_blob":
            data = check(get_blob(p["object_blob"]), row["object"], row["module"])
        else:
            raise RuntimeError("Unknown exact object transport")
        if p.get("receipt"):
            receipt_raw = get_blob(p["receipt"])
            accepted_receipt_record(row, json.loads(receipt_raw))
            (OUT / (row["module"].replace(".", "__") + ".original.json")).write_bytes(receipt_raw)
        else:
            require(kind == "original_partial_archive_member",
                    "Non-legacy original receipt required")
            require(p["original143"]["source_sha256"] == row["source"]["sha256"] and
                    p["original143"][".olean"]["sha256"] == row["object"]["sha256"] and
                    p["original143"][".olean"]["bytes"] == row["object"]["bytes"],
                    "Legacy accepted source/object binding")
        path = dest / row["destination"]
        require(path.resolve().is_relative_to(dest.resolve()), "Destination escape")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(0o444)
        rows.append({"module": row["module"], "source": row["source"],
                     "object": row["object"], "mode": "0444", "provider": kind})
    save(OUT / "RESTORE_RECEIPT.json",
         {"status": "EXACT_ACCEPTED_COPIES", "objects": rows,
          "accepted_compiler_invocations": 0, "accepted_kernel_replays": 0})
    return dest


def audits(text,expected):
    pattern=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.S)
    rows=[]
    for match in pattern.finditer(text):
        ax=[] if match.group(2) is None else [v.strip() for v in match.group(2).split(",") if v.strip()]
        rows.append({"declaration":match.group(1),"axioms":ax})
    require([r["declaration"] for r in rows]==expected,"Exact ordered audits required")
    require(all(set(r["axioms"])<={"propext","Classical.choice","Quot.sound"} for r in rows),"Unapproved axiom")
    require("sorryAx" not in text,"Admitted proof")
    return rows
def invoke(target,limit,lean,imports,index):
    folder=OUT/("source_"+str(index));folder.mkdir(exist_ok=False)
    source=get_blob(target["source"])
    require(imports_of(source)==target["imports"],"New source imports")
    work=OUT.parent/("native311-source-"+str(index)+"-"+os.environ["GITHUB_RUN_ID"])
    path=work/target["relative_source"];path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(source)
    (folder/"SOURCE.lean.txt").write_bytes(source)
    obj=folder/(target["module"].split(".")[-1]+".olean")
    command=[str(lean),"-j","1","-o",str(obj),target["relative_source"]]
    env=dict(os.environ)
    for key in ("LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH","GITHUB_TOKEN","GH_TOKEN"): env.pop(key,None)
    env["LEAN_PATH"]=str(imports);env["LEAN_NUM_THREADS"]="1"
    def constrain():
        resource.setrlimit(resource.RLIMIT_AS,(limit["address_space_bytes"],limit["address_space_bytes"]))
    save(folder/"SOURCE_CONSUMED.json",{"status":"CONSUMED_BEFORE_PROCESS_ENTRY","target":target,
        "command":command,"limits":limit,"reentry_allowed":False,"unknown_outcome_requires_preservation":True})
    emit_cloud_files(folder)
    started=time.monotonic();timed_out=False
    with (folder/"STDOUT.txt").open("xb") as out,(folder/"STDERR.txt").open("xb") as err:
        process=subprocess.Popen(command,cwd=work,env=env,stdout=out,stderr=err,preexec_fn=constrain,start_new_session=True)
        try: code=process.wait(timeout=limit["timeout_seconds"])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    elapsed=time.monotonic()-started
    out=(folder/"STDOUT.txt").read_bytes();err=(folder/"STDERR.txt").read_bytes()
    result={"schema":"P196_SINGLE_NEW_CLOUD_ORIGINAL_V1","module":target["module"],"source":target["source"],
        "status":"TIMEOUT" if timed_out else "REJECTED","exit_code":code,"elapsed_seconds":elapsed,
        "limits":limit,"original_invocations":1,"accepted_provider_invocations":0,
        "stdout":{"bytes":len(out),"sha256":sha(out)},"stderr":{"bytes":len(err),"sha256":sha(err)},
        "adoptable_object":False}
    if obj.exists():
        b=obj.read_bytes();result["candidate_object"]={"bytes":len(b),"sha256":sha(b),"git_blob":blobsha(b)}
    if code==0 and not timed_out and obj.exists():
        try:
            result["printed_axioms"]=audits(out.decode("utf-8"),target["audits"])
            result["status"]="PASS";result["adoptable_object"]=True
        except (ValueError,RuntimeError) as exc: result["audit_error"]=str(exc)
    save(folder/"RECEIPT.json",result)
    print(json.dumps({k:result[k] for k in ("module","status","elapsed_seconds","exit_code","adoptable_object")}),flush=True)
    return result

EMITTED_CLOUD_FILES=set()
def emit_cloud_files(folder):
    import zlib
    for path in sorted(folder.rglob("*")):
        if not path.is_file(): continue
        name=str(path.relative_to(OUT))
        if name in EMITTED_CLOUD_FILES: continue
        raw=path.read_bytes()
        compressed=zlib.compress(raw,9)
        encoded=base64.b64encode(compressed).decode("ascii")
        parts=[encoded[i:i+12000] for i in range(0,len(encoded),12000)]
        print("P196_CLOUD_FILE "+json.dumps({"path":name,"bytes":len(raw),
            "sha256":sha(raw),"git_blob":blobsha(raw),"zlib_bytes":len(compressed),
            "zlib_sha256":sha(compressed),"parts":len(parts)},sort_keys=True),flush=True)
        for index,data in enumerate(parts):
            print("P196_CLOUD_CHUNK "+json.dumps({"path":name,"index":index,"data":data},
                sort_keys=True),flush=True)
        EMITTED_CLOUD_FILES.add(name)

def main():
    raw=(HERE/"RESTORE_MANIFEST.json").read_bytes();m=json.loads(raw)
    require([x["source"]["git_blob"] for x in m["subjects"]]==TARGETS,"Only the Root-frozen native34 subjects")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},"Unchanged limits")
    require(m["provider_count"]==735,"Frozen accepted cone")
    require(type(FROZEN_TARGET_COUNT) is int and FROZEN_TARGET_COUNT>0,"Root must freeze the native34 target count")
    require(len(TARGETS)==FROZEN_TARGET_COUNT and len(set(TARGETS))==FROZEN_TARGET_COUNT,"Unique source identities")
    planned={r["module"] for r in m["providers"]}|set(OFFICIAL_SDK_MODULES)
    require(not set(TARGETS)&{r["source"]["git_blob"] for r in m["providers"]},"No accepted source reentry")
    for target in m["subjects"]:
        require(target["module"] not in planned,"New module only")
        require(all(n in planned for n in target["imports"]),"Closed topological import graph")
        planned.add(target["module"])
    guard(raw,json.loads((HERE/"ACTIVATE.json").read_bytes()))
    (OUT/"RESTORE_MANIFEST.json").write_bytes(raw)
    lean=install_runtime(m);sdk=official_sdk_modules(lean,m);imports=restore(m);results=[];blocked=[];installed=[]
    available={r["module"] for r in m["providers"]}|sdk
    emit_cloud_files(OUT)
    for index,target in enumerate(m["subjects"]):
        missing=[n for n in target["imports"] if n not in available]
        if missing:
            record={"status":"UNINVOKED_MISSING_ACCEPTED_SUPPLIER","module":target["module"],
                    "source":target["source"],"missing_modules":missing,"original_invocations":0}
            blocked.append(record)
            folder=OUT/("source_"+str(index));folder.mkdir(exist_ok=False)
            save(folder/"UNINVOKED.json",record);emit_cloud_files(folder)
            continue
        result=invoke(target,m["limits"],lean,imports,index);results.append(result)
        if result["status"]=="PASS":
            require(result["adoptable_object"] is True,"New supplier adoption")
            obj=OUT/("source_"+str(index))/(target["module"].split(".")[-1]+".olean")
            data=check(obj.read_bytes(),result["candidate_object"],"New audited supplier")
            destination=imports/(target["module"].replace(".","/")+".olean")
            require(destination.resolve().is_relative_to(imports.resolve()),"New destination escape")
            require(not destination.exists(),"Never replace accepted provider")
            destination.parent.mkdir(parents=True,exist_ok=True)
            with destination.open("xb") as f:
                f.write(data);f.flush();os.fsync(f.fileno())
            destination.chmod(0o444)
            available.add(target["module"])
            record={"module":target["module"],"source":target["source"],
                    "object":result["candidate_object"],"audits":result["printed_axioms"],
                    "mode":"0444","accepted_provider_invocations":0}
            installed.append(record)
            save(OUT/("source_"+str(index))/"INSTALLED_SUPPLIER.json",record)
        emit_cloud_files(OUT/("source_"+str(index)))
    save(OUT/"BATCH_RECEIPT.json",{"results":results,"selected_source_count":len(TARGETS),
        "uninvoked":[x["source"]["git_blob"] for x in blocked],"blocked":blocked,
        "installed_new_suppliers":installed,
        "accepted_provider_invocations":0,"automatic_reentry_allowed":False})
    emit_cloud_files(OUT)
    return 0 if len(results)==len(TARGETS) and not blocked and all(x["status"]=="PASS" for x in results) else 1
if __name__=="__main__":
    try: sys.exit(main())
    except Exception as exc:
        save(OUT/"CONTROLLER_FAILURE.json",{"error_type":type(exc).__name__,
            "message":str(exc) if isinstance(exc,RuntimeError) else "Controller stopped; preserve evidence and source-consumption state.",
            "consumed_sources":[str(p.relative_to(OUT)) for p in OUT.glob("source_*/SOURCE_CONSUMED.json")],
            "frames":[{"file":Path(f.filename).name,"line":f.lineno,"function":f.name} for f in traceback.extract_tb(exc.__traceback__)],
            "automatic_retry_allowed":False})
        emit_cloud_files(OUT)
        print("Controller stopped. Preserve evidence; no automatic reentry is permitted.",file=sys.stderr)
        sys.exit(2)
