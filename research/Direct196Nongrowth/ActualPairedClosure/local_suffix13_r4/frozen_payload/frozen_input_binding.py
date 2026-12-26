#!/usr/bin/env python3
"""Bind Root's frozen actual20/old57 inventory; never execute proof tools.

This is a copy adapter for an already reviewed closure, not a new admission of
its suppliers. Original per-module acceptance/context records remain verbatim
in ACCEPTED_OLD57_INPUTS.json. Only selected traces are copied; nonselection is
not evidence of historical absence. Descriptor models cannot validate objects.
"""
from __future__ import annotations
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys

sys.dont_write_bytecode = True
CANONICAL = "18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e"
CANONICAL_DIRECTORY = "research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1"
BRANCH = None
PLAN_PIN = {'bytes': 2444098, 'sha256': '2dbf96e9ebeb18900e5f9ddffc4b623e58e9142b7855aa240ae2bf5bb5f7fdab', 'git_blob': 'b6b600f91d718a5816b30d941b3d5cf214ddf88f'}
CURRENT_SOURCE_BINDINGS = {'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineContinuation': {'original': {'bytes': 21130, 'sha256': 'cc88f2db95cbfc40b8c0080a9bf0199e5c7a42e73bdc47a2a6815a96596e2dda', 'git_blob': '36eca80d11475e18a477092a2bbba53f25e49131', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineContinuation/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 21334, 'sha256': '30ef0b1646a33ba6b61ce35a913c1fa9bc132c2f5a06d1e3730d5b9813591a3f', 'git_blob': 'e7557a09806189a7a4192de798f540927da261ff', 'ref': 'bf1a113a98a4e93885b6c805819b7da0e41bd261', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r2/ElevenSixFourteenQSixteenFiveNineContinuation.lean.txt'}, 'original_source_authority': {'ref': 'f0a0d6820c875b70f5d242f73e664cd6bd88c86e', 'path': 'research/checkpoints/serotine91-eleven-six-fourteen-q-sixteen-five-nine-continuation-20261224'}, 'repaired': True, 'prior_r1_current': {'bytes': 21193, 'sha256': 'cf5b2d60f8ca5106e042846dabf8893e6fe4f112d5c1b58b007fa7c5b58148c1', 'git_blob': '63aac3cbdffdc429f6985ca72c37db3f9b7dc10f', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineContinuation.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}}, 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveNineThirteen': {'original': {'bytes': 23405, 'sha256': '0a13cb0b22928803e46f1fda17fe56307f044e5a47710c1c0d98e6869d27e98a', 'git_blob': 'f6da337f771c77b470bd76d6328f497e039af00b', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenIncomingFiveNineThirteen/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 23418, 'sha256': '5f035f126aca51d1ca2582bad3daebc8aa30b3a7395eeee460b720b694b964c6', 'git_blob': '0fcea73e0d9c0362db44e57149ef4f12a12eecfe', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenIncomingFiveNineThirteen.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'ref': 'a81fdfda0be84f284047df49eb840c16ca62011b', 'path': 'research/checkpoints/serotine91-eleven-six-fourteen-incoming-five-nine-thirteen-20261224'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineThirteen': {'original': {'bytes': 15502, 'sha256': '2de54c52d6e4e4763a9486e456dd0a38a1afa2480b5f874b0b446b97b29ef7b7', 'git_blob': '912aa18e27a6091e3b26f700a003d583412e4edf', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineThirteen/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 15656, 'sha256': 'caf8ea096d3aecfee11440dce9eca7bd08be6a79ab62e74a6fa7c49000f6110d', 'git_blob': '254ecba25ed90e0c41a5297a85ac77def4e4899d', 'ref': 'bf1a113a98a4e93885b6c805819b7da0e41bd261', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r2/ElevenSixFourteenQSixteenFiveNineThirteen.lean.txt'}, 'original_source_authority': {'ref': 'a81fdfda0be84f284047df49eb840c16ca62011b', 'path': 'research/checkpoints/serotine91-eleven-six-fourteen-q-sixteen-five-nine-thirteen-20261224'}, 'repaired': True, 'prior_r1_current': {'bytes': 15515, 'sha256': 'ef845061f7d6c3edd8deb534e86b8f0b3440535da7de1e21fa7f3a55398b5e6b', 'git_blob': 'ef9de26c4132483a396c9c11ade4cf591bd6b251', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineThirteen.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}}, 'P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter': {'original': {'bytes': 6298, 'sha256': '194aec02e3b9fa313c0ca947ab78a1f50b093661d672695937da503af8aec4bb', 'git_blob': 'ef44cd37d9208def4ec1d4b4d331a4dd48a1ba8e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenUniformNineRunCenter/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 6298, 'sha256': '194aec02e3b9fa313c0ca947ab78a1f50b093661d672695937da503af8aec4bb', 'git_blob': 'ef44cd37d9208def4ec1d4b4d331a4dd48a1ba8e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenUniformNineRunCenter/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'original_source_authority': {'bytes': 29392, 'sha256': '9a59a7fa14e0a1fd42ee75c3f32d7521624ed2e0eb16459cf1f03d663ae1ff68', 'git_blob': '4dbc09d9e208b8044ebb6d398ed3c14521687443', 'original_blob': '4dbc09d9e208b8044ebb6d398ed3c14521687443'}, 'repaired': False}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFour': {'original': {'bytes': 16218, 'sha256': '51e87e41a703f34f77235b635c8df9908451db888c45237931d612ccfe770cdb', 'git_blob': 'da3b84adf625f4e13401fdf67c67caebd34a86bb', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineFirstFour/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 16231, 'sha256': '46b956c071bb7c903b723d68ea3b781d1b4a0dd77fc9c756d20a204718479ca8', 'git_blob': '53c571948c7790ae838ea9b575d2d03fe5c78f6e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineFirstFour.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 123226, 'sha256': 'ed5f896e2d060cd807d2190604d93332718ba78287b3c20562b87b0e1b016cf1', 'git_blob': 'e797cce4652ccdbda6a93b7c7c98be7d2399e92b', 'original_blob': 'e797cce4652ccdbda6a93b7c7c98be7d2399e92b'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFourQCover': {'original': {'bytes': 15711, 'sha256': 'cf562b86d93f6d440bc561eac84aeff874c9254352447e0df2e0c15c41f3feed', 'git_blob': 'a825773a85cae751c0ab39da21c7be85deb0db3c', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineFirstFourQCover/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 15865, 'sha256': '03f0dd7b4cc6225d9e71d7778dec1f3ddf4ce056a720985ed4a3ae297b52bcf0', 'git_blob': '0d91b8cbcf0b66f4f5da7afcb4fcb7c2395c92ad', 'ref': '03ab88a1a975dde1c055ed7f51e82d6ac28a81e0', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r3/repaired/ElevenSixFourteenQSixteenFiveNineFirstFourQCover.lean.txt'}, 'original_source_authority': {'bytes': 183686, 'sha256': '080cf435fd1963531a0bc5355b9346d0f9c40558068c66c96ba1fc71f00ba258', 'git_blob': '950a6beb351d89b6be10389e6cbc846581c829d1', 'original_blob': '950a6beb351d89b6be10389e6cbc846581c829d1'}, 'repaired': True, 'prior_r2_current': {'bytes': 15724, 'sha256': '0a3dc109e6403f359438a859cfd093d3f9d08084ee6efaa880fc4eebfa451d7c', 'git_blob': '8226c98490695a52b5dad25dfd4cc9cdab53be5e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineFirstFourQCover.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}}, 'P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition': {'original': {'bytes': 9774, 'sha256': '5ce8a7abdd8e7e3ceec8166e3e37c498a661864c64c47aad6842cd66ca4531cc', 'git_blob': 'ff570d83624f7190c35f39818db9a8523b8f6df6', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenUniformFirstFourTransition/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 9774, 'sha256': '5ce8a7abdd8e7e3ceec8166e3e37c498a661864c64c47aad6842cd66ca4531cc', 'git_blob': 'ff570d83624f7190c35f39818db9a8523b8f6df6', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenUniformFirstFourTransition/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'original_source_authority': {'bytes': 96902, 'sha256': 'f6a16f00ca7ee188179d1e3290ef1291e88a4aba3da7e958587db1e002dbf4b8', 'git_blob': '34969a70099863c781c303bfc1182a6e2ab679ff', 'original_blob': '34969a70099863c781c303bfc1182a6e2ab679ff'}, 'repaired': False}, 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour': {'original': {'bytes': 24960, 'sha256': '5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c', 'git_blob': 'a0d6c0c0d62ce4eeef2e77aa587e9a2911a4fe35', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenAfterFirstFour/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 25047, 'sha256': '95f107279f8a515d045d19c231ae00eaa3e613ebb6cb3e9ce37d394e916be064', 'git_blob': 'b22f7e08e45d0496f355b0b35c9ef734ed648f19', 'ref': '4094f6c2623dc1d5c943d5ca208f7392b38e0473', 'path': 'research/Direct196Nongrowth/ElevenSixFourteenAfterFirstFour/observed_r4/ElevenSixFourteenAfterFirstFour.r4.lean.txt'}, 'original_source_authority': {'bytes': 224013, 'sha256': 'bdcdaa091d81024fd57e3d958bc9a0afd878a78d4281dc8f66497e842330819e', 'git_blob': 'd54557efab7c0384ea5a9bde167dcaa9870b437e', 'original_blob': 'd54557efab7c0384ea5a9bde167dcaa9870b437e'}, 'repaired': False, 'prior_r2_current': {'bytes': 24960, 'sha256': '5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c', 'git_blob': 'a0d6c0c0d62ce4eeef2e77aa587e9a2911a4fe35', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenAfterFirstFour/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'prior_r3_current': {'bytes': 25054, 'sha256': '8f9a5c3d3ac748eaf75817b43b20da2f07b1cd06d604c345d4b701d172c92af9', 'git_blob': '6bd35b599547de62b74c0cf0b39e422f35e4f7b2', 'ref': '03ab88a1a975dde1c055ed7f51e82d6ac28a81e0', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r3/repaired/ElevenSixFourteenAfterFirstFour.lean.txt'}, 'r4_observed_repair': {'packet': {'bytes': 187393, 'sha256': 'cf561a4213865608025a23272124fcb8affe2faaa1e9fe2ab2849e4301fa16ae', 'git_blob': 'bb51b0dff472e7d3a11ba922a3c83312cca0221a'}, 'review': {'bytes': 33409, 'sha256': 'eea2294047ac07598c226b5f86b822e1522797ed28f75c1a4bdc4db7b7ce7d2c', 'git_blob': '6bac4f9d0e428e4f629d724f40c1f37b205ac9b0'}}}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFour': {'original': {'bytes': 19014, 'sha256': 'f825f1a4d88020acf874fa1d798689bd0e88958478291f3c3fb8c03b3e8df417', 'git_blob': 'dfd97979a3d7253b8d00dea35dec185d7ca8105d', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineAfterFirstFour/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 19027, 'sha256': 'f577ffad9bc4e80263310c3feb10c637897e956ed7c402bc6c77e367f4432f8f', 'git_blob': '5a21ac956f78bb1552c1ef2e3216cb16c7f04ce7', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineAfterFirstFour.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 291265, 'sha256': '04a0fa1db38cb0cb2446fc8f2fd23a1ded418b141a717fa9c2d9323faff1c671', 'git_blob': '28bfd23a0d0245c0cd3cb358a8db1ef00ff61c4d', 'original_blob': '28bfd23a0d0245c0cd3cb358a8db1ef00ff61c4d'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation': {'original': {'bytes': 77422, 'sha256': '832b949237b03bbb5b42434d24efbcfd279bb3915f982f534588dc19da9af81f', 'git_blob': '8ac78570b7ee11eaac82f595dbc639d6a41df07d', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 77858, 'sha256': '9cd664e024afb6309e01d3e8ce7d6c18270ab282dac0ae2d10f73b44539d26b2', 'git_blob': '8b8f013ebf157a3606973f95ec80fac78b3a2e53', 'ref': '03ab88a1a975dde1c055ed7f51e82d6ac28a81e0', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r3/repaired/ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation.lean.txt'}, 'original_source_authority': {'bytes': 357789, 'sha256': '31af2eb3da62658356053731c3875729c261b364738116f30de5097887e994bd', 'git_blob': '26405f4fac6ef7e97f1d65755dfa5be77cf0e3b5', 'original_blob': '26405f4fac6ef7e97f1d65755dfa5be77cf0e3b5'}, 'repaired': True, 'prior_r2_current': {'bytes': 77435, 'sha256': '414009d4639285e31d56d31099e28e68e547bea777d5faaf34ab890e3bf41553', 'git_blob': 'fed4537ec1bc04975960df6d8e18d1ea7a0b6189', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}}, 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFourCenterGap': {'original': {'bytes': 2196, 'sha256': '9f027f1cd60673936055951adf4c278dacaeec7c77b79d9e4d36144b8b29c619', 'git_blob': '3fa81fa5582e077ab4d224097fe20a34f24b0da9', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenAfterFirstFourCenterGap/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 2196, 'sha256': '9f027f1cd60673936055951adf4c278dacaeec7c77b79d9e4d36144b8b29c619', 'git_blob': '3fa81fa5582e077ab4d224097fe20a34f24b0da9', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenAfterFirstFourCenterGap/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'original_source_authority': {'bytes': 25493, 'sha256': 'c86215ef788d3b220d44f1d64ce751d6e045b01f6f17e0354a2151f7133948ef', 'git_blob': 'd981ee45da6d448d4787a30ab1de27569aa42a88', 'original_blob': 'd981ee45da6d448d4787a30ab1de27569aa42a88'}, 'repaired': False}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineUniversalSecondCenterGap': {'original': {'bytes': 24066, 'sha256': '51b6212d1381a6e0964371158ba5ee303769a1aa7ef379ff7fbc78a854cfb913', 'git_blob': '828f99905d6c18601d781383e0927663dcb7ef26', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineUniversalSecondCenterGap/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 24079, 'sha256': 'eab97a335847a21e519be1c7016ec3989d6c6609cefdb9077e8ec768cadce237', 'git_blob': '251bad06772d04692cffc2cbe5e4c53d8b65eaab', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineUniversalSecondCenterGap.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 680123, 'sha256': 'b1a3be5fc3c35a5bb0f723744aa92081e67c9bea94afeca7ca97e893024f763e', 'git_blob': 'fefef10c1ee46d795c1f10468b66e90eece1783b', 'original_blob': 'fefef10c1ee46d795c1f10468b66e90eece1783b'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineNoSecondReturn': {'original': {'bytes': 21202, 'sha256': '78a5019a778d1e86f97362a4176690f67ee24a0c5008ef403a94de3dc7258023', 'git_blob': 'd7c804064c1b9aa6134c5a59b6eeb3af0c40e8c7', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineNoSecondReturn/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 21215, 'sha256': '18ad4ef1d9db9ed3631ff9a4d1959aaec86af1bb81ffde02ac6ed338ca6def1d', 'git_blob': '2dec24f4aa3f84d3d2b00111448e9e5356f082e1', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineNoSecondReturn.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 539857, 'sha256': 'fc602b6227d4b3313a8e7613c2e823f36e3c628689db3c6630e3a3f100969cf3', 'git_blob': '69df1ad532bf1ac95f2b1c358ce0c9f0d245380e', 'original_blob': '69df1ad532bf1ac95f2b1c358ce0c9f0d245380e'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRRun': {'original': {'bytes': 32343, 'sha256': 'bc247bd04fe16af38925a356a71aa786802e4eae2d1e8dd79497c7e1b5a66ff2', 'git_blob': 'ee172d74ea174ded9e3c6e18e38306a8bcca1795', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineSwappedRRun/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 32356, 'sha256': '4977824b4c264e44acbdf76170bcd6d2abb143a4529cf38732311393287763ff', 'git_blob': '34522f21335818db32448efaca6e89eedb9cc263', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineSwappedRRun.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 1003171, 'sha256': 'cec151874801120a532381a6e03de2e670e3b53136b4d2db9ebd8c9c08c95727', 'git_blob': 'bf63a5281d11bb931970c1002615beae1807ea8a', 'original_blob': 'bf63a5281d11bb931970c1002615beae1807ea8a'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn': {'original': {'bytes': 29569, 'sha256': '6ff5b12988b915fd3d7a28f5bb1530f83da09cd29c4281bc2348bd0f63fb511b', 'git_blob': 'a3d1fa8f1cdd083f134901c0060a536fe84ef148', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 29582, 'sha256': 'e564d2bf7c963b84240c0b468a01e991171f67e512957cdec2ec222dcc4c4ac6', 'git_blob': 'dc0d9bbe52a39a457fc4dbdc451337f4356e2308', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 1102282, 'sha256': '6e5575bf22f853b4c9a237ac0c6bfe081abe8af23e8e5d594ef30a302535d253', 'git_blob': 'a0b636bf23a2a86761664d2652c198acb72abc7c', 'original_blob': 'a0b636bf23a2a86761664d2652c198acb72abc7c'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRReturnWidth': {'original': {'bytes': 34428, 'sha256': '3aee35875f7cc9a139d7ff3beca84b580c63a5d03ed9392fac7662e5b80574e9', 'git_blob': '810920209f9b0039355806493e6fe9b01bc4bc5e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineSwappedRReturnWidth/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 34441, 'sha256': '03f3a77dd0b278b8754c7fb0699000c48899b6f2eb64aa525b6a9d1d042fb31a', 'git_blob': 'fb92b2bc88f37673b9cdafb972f5038e263a7787', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineSwappedRReturnWidth.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 1282871, 'sha256': 'fa776f207134ae8b7116b7895e3f558e5b60e69822c37b029f373f5870e1b03f', 'git_blob': '8164683e1cae879062038f2d06c4e57d4cd2192a', 'original_blob': '8164683e1cae879062038f2d06c4e57d4cd2192a'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourFollowing': {'original': {'bytes': 38022, 'sha256': '5ac9b928a9622c9ec6207df7de380fd600995b8207b4354d44cd3917d8e3cb39', 'git_blob': '56218bd956ed9342099666c252809a30ed810b19', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourFollowing/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 38035, 'sha256': 'cd6854cb30f8278768144d88bfdd5b238b2a89108b420844e5668ed79abd809f', 'git_blob': 'e644dff3a226b6613c9fea6242bf76c5399fda30', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourFollowing.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 1318584, 'sha256': '54acfb0697f0a1b28bd69ffa1074095d0591343010d167d20caaebdae0f32106', 'git_blob': '7a976cd437c54ac3637b92a49dd4eb18a0bac3f0', 'original_blob': '7a976cd437c54ac3637b92a49dd4eb18a0bac3f0'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourMirroredExit': {'original': {'bytes': 5572, 'sha256': 'c0358e1ef8510df035e9b635dbdaea577c85650ea7f63488ef283ffb7ad88d1f', 'git_blob': 'bae2c985d03cb893cce7febe6a88f7b0837e40d2', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenSwappedRFiveFourMirroredExit/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 5713, 'sha256': 'a204b9fc4ed8cea82812eb24499361d229c3e1cc37baf31ca46fc0a06bbbeb16', 'git_blob': 'df798ccb8e9649b8d5345e4ad46633a93d3d454b', 'ref': '03ab88a1a975dde1c055ed7f51e82d6ac28a81e0', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r3/repaired/ElevenSixFourteenSwappedRFiveFourMirroredExit.lean.txt'}, 'original_source_authority': {'bytes': 249691, 'sha256': '48a258b51ef27509ae06283fa77b6de84d0c1738095624a655e1c6c84e333c16', 'git_blob': '01fb5230c64071d1f708695d5654e5dfa8dcd3fd', 'original_blob': '01fb5230c64071d1f708695d5654e5dfa8dcd3fd'}, 'repaired': False, 'prior_r2_current': {'bytes': 5572, 'sha256': 'c0358e1ef8510df035e9b635dbdaea577c85650ea7f63488ef283ffb7ad88d1f', 'git_blob': 'bae2c985d03cb893cce7febe6a88f7b0837e40d2', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenSwappedRFiveFourMirroredExit/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredExit': {'original': {'bytes': 43109, 'sha256': '79b2fce69ab6adcdf9517545a46a517b5da4f9e8e942b44d614f2459a5dac644', 'git_blob': 'a0ea14427c0584ea9f89e6e5125772d140238dd4', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredExit/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 43122, 'sha256': 'bd6a5d8b8b91a0147498aa5445ef9ae68324a7b8c96126b72bc9139e9def653c', 'git_blob': '973de7a95561bdc8530dd4febac52e983c563b17', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredExit.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 1460454, 'sha256': '7474705184c87742342c09a1a503a491fef3609e0cf826a13dceff2f369ef756', 'git_blob': '417480bbe60ebe562b7d7bb6e7085395485f4587', 'original_blob': '417480bbe60ebe562b7d7bb6e7085395485f4587'}, 'repaired': True}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet': {'original': {'bytes': 51857, 'sha256': '8b268c31baef648c03e2d1a2a2790e041260f6e1d41033fd57d8f422a1a6166e', 'git_blob': '4817c39d5fcbd7d33e967b07ed88924c79fe2db4', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'current': {'bytes': 51870, 'sha256': 'a00997648c3c76a2d511651b981b6dcede1cd1d88c96f02674667d1ca14a7d69', 'git_blob': '61a3a1396200e6a4ada1c0e04a4ff47b8901243e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_source_authority': {'bytes': 1624149, 'sha256': '77cd2e7c918767c55762bf0c8c6d1900e93feb12270d8896f823f0015bad20e4', 'git_blob': '097ee36722626afca55b44f5d6b2462a092e601e', 'original_blob': '097ee36722626afca55b44f5d6b2462a092e601e'}, 'repaired': True}}
OLD_PIN = {"bytes": 303827, "sha256": "848c99a2b320acc6e0a7e50339fc76955d3adf89b3e2b2027a71fee3c3172725", "git_blob": "54380d1eeea2738e018a7c1d18a8dcbf3bed78f8"}
CHECKS_PIN = {"bytes": 5075, "sha256": "14b833d2fff159bb6878f552dfda12b5793f667557bde60ce5c2e5577a79c28b", "git_blob": "05f42223440847c46a99c2a92b952474403c88b5"}
API_PIN = {"bytes": 71965, "sha256": "49d6182864c1fb1ecac897871b845c0215f226c0c8f7dd45bbdb6ebbaf8985ce", "git_blob": "147e12fe220e1624375d4e792f554d2490dd7614"}
PREFIX_PIN = {'bytes': 1400878, 'sha256': '836ae199101e4c7d27a9d9e747492ac6df56b5ed7d07db79be0f938f440911f5', 'git_blob': 'cb444f829cb68d67d1d70915b8d3941002a31f22'}
PREFIX_MODULES = {'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineContinuation': {'module': 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineContinuation', 'original_index': 0, 'source': {'bytes': 21334, 'sha256': '30ef0b1646a33ba6b61ce35a913c1fa9bc132c2f5a06d1e3730d5b9813591a3f', 'git_blob': 'e7557a09806189a7a4192de798f540927da261ff'}, 'object': {'bytes': 2376728, 'sha256': 'ea4040b56895ac660373da9958f8271c8848d8d76014fbe948f7470ca698d854', 'git_blob': 'e3e663332cc847996f7e863051602d24d271a83d'}, 'selected_trace': None, 'trace_policy': 'No new prefix trace selected. Selection does not rewrite historical trace status.', 'source_origin': {'ref': 'bf1a113a98a4e93885b6c805819b7da0e41bd261', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r2/ElevenSixFourteenQSixteenFiveNineContinuation.lean.txt'}, 'original_source_authority': {'bytes': 21334, 'sha256': '30ef0b1646a33ba6b61ce35a913c1fa9bc132c2f5a06d1e3730d5b9813591a3f', 'git_blob': 'e7557a09806189a7a4192de798f540927da261ff', 'ref': 'bf1a113a98a4e93885b6c805819b7da0e41bd261', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r2/ElevenSixFourteenQSixteenFiveNineContinuation.lean.txt'}, 'original_result_path': 'modules/00-ElevenSixFourteenQSixteenFiveNineContinuation/result.json', 'original_result': {'bytes': 14977, 'sha256': '2136f044d18cdee246e4866121bfd346fa74b5074c2bb837ef29e631fecb2311', 'git_blob': '036ad69f918f7003fa0d245ce6effe095964cd1d'}, 'original_control': {'bytes': 1600721, 'sha256': '766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa', 'git_blob': '3bcb1b1d25e13332334c13fc5d7bd22271fb4109'}, 'full_endpoints': ['P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineContinuation.actual196_q_sixteen_five_nine_next'], 'audit': {'bytes': 7572, 'sha256': 'd8cb457f76f9f36fef44c87cce887ede1c444e3ff39da52b40cd5a1c4ba10392', 'git_blob': 'b4556e632d91b92509809172e7a75bb5cef46519'}, 'local_source_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenQSixteenFiveNineContinuation.lean', 'local_object_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenQSixteenFiveNineContinuation.olean'}, 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveNineThirteen': {'module': 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveNineThirteen', 'original_index': 1, 'source': {'bytes': 23418, 'sha256': '5f035f126aca51d1ca2582bad3daebc8aa30b3a7395eeee460b720b694b964c6', 'git_blob': '0fcea73e0d9c0362db44e57149ef4f12a12eecfe'}, 'object': {'bytes': 2056528, 'sha256': 'c15b724531a1ed0a4a5a55128bc679713aab546ca36dbd8ca0205cd5f58a4c35', 'git_blob': 'd67d3471bcef67a5b2cf0628c61bc6076bf7a5b8'}, 'selected_trace': None, 'trace_policy': 'No new prefix trace selected. Selection does not rewrite historical trace status.', 'source_origin': {'ref': '0d5e74d84be5544925449600a3e64e340caf99e3', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenIncomingFiveNineThirteen.lean.txt'}, 'original_source_authority': {'bytes': 23418, 'sha256': '5f035f126aca51d1ca2582bad3daebc8aa30b3a7395eeee460b720b694b964c6', 'git_blob': '0fcea73e0d9c0362db44e57149ef4f12a12eecfe', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenIncomingFiveNineThirteen.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_result_path': 'modules/01-ElevenSixFourteenIncomingFiveNineThirteen/result.json', 'original_result': {'bytes': 16265, 'sha256': '70df477b356bfe7179e73b8d5f594a74121a65e3e05d83df71138b6851b7f0e0', 'git_blob': '0fa14595ca71d6dea906c1d5e0d5fb7278a6bf3d'}, 'original_control': {'bytes': 1600721, 'sha256': '766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa', 'git_blob': '3bcb1b1d25e13332334c13fc5d7bd22271fb4109'}, 'full_endpoints': ['P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveNineThirteen.actual196_five_nine_incoming_thirteen'], 'audit': {'bytes': 8746, 'sha256': 'afdcaa323d63b93e1c4b5e8e70bab2414f962d4b9e388a9816c4a1087d129bfd', 'git_blob': '8e8b5c60fb62c08f27d86bf7d492a5ed1701e192'}, 'local_source_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenIncomingFiveNineThirteen.lean', 'local_object_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenIncomingFiveNineThirteen.olean'}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineThirteen': {'module': 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineThirteen', 'original_index': 2, 'source': {'bytes': 15656, 'sha256': 'caf8ea096d3aecfee11440dce9eca7bd08be6a79ab62e74a6fa7c49000f6110d', 'git_blob': '254ecba25ed90e0c41a5297a85ac77def4e4899d'}, 'object': {'bytes': 903792, 'sha256': 'feb14d5d37e40b62cc3f7f7303b068b99aa2ad20a0ecb8ec12d4ae6fda387a51', 'git_blob': '4126b7978e4b3472c23d83b2e2d61eeda60e912f'}, 'selected_trace': None, 'trace_policy': 'No new prefix trace selected. Selection does not rewrite historical trace status.', 'source_origin': {'ref': 'bf1a113a98a4e93885b6c805819b7da0e41bd261', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r2/ElevenSixFourteenQSixteenFiveNineThirteen.lean.txt'}, 'original_source_authority': {'bytes': 15656, 'sha256': 'caf8ea096d3aecfee11440dce9eca7bd08be6a79ab62e74a6fa7c49000f6110d', 'git_blob': '254ecba25ed90e0c41a5297a85ac77def4e4899d', 'ref': 'bf1a113a98a4e93885b6c805819b7da0e41bd261', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r2/ElevenSixFourteenQSixteenFiveNineThirteen.lean.txt'}, 'original_result_path': 'modules/02-ElevenSixFourteenQSixteenFiveNineThirteen/result.json', 'original_result': {'bytes': 17387, 'sha256': 'fc8e999bc4158a1f93749f913d578d86e641f26d69fb92136d275868e3515d9d', 'git_blob': '897c61463508822519925a1d2931e4c009e4c57f'}, 'original_control': {'bytes': 1600721, 'sha256': '766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa', 'git_blob': '3bcb1b1d25e13332334c13fc5d7bd22271fb4109'}, 'full_endpoints': ['P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineThirteen.actual196_q_sixteen_five_nine_thirteen'], 'audit': {'bytes': 9749, 'sha256': '5810f8c027e69e5c8dc1797f2dda5cd31c59ef1eff5f248e95c8d7452c2de8a5', 'git_blob': 'ba13998860b4371996ffbf7835dadeb7645f4a6f'}, 'local_source_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenQSixteenFiveNineThirteen.lean', 'local_object_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenQSixteenFiveNineThirteen.olean'}, 'P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter': {'module': 'P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter', 'original_index': 3, 'source': {'bytes': 6298, 'sha256': '194aec02e3b9fa313c0ca947ab78a1f50b093661d672695937da503af8aec4bb', 'git_blob': 'ef44cd37d9208def4ec1d4b4d331a4dd48a1ba8e'}, 'object': {'bytes': 888864, 'sha256': '12a1ef58a4ab3125e1d75126ada53600ec15d62445bcd8d3be2e99ee1e8e2fb4', 'git_blob': 'b90103cccd3201b12a110434e93937ebfd404a09'}, 'selected_trace': None, 'trace_policy': 'No new prefix trace selected. Selection does not rewrite historical trace status.', 'source_origin': {'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenUniformNineRunCenter/source.lean.txt'}, 'original_source_authority': {'bytes': 6298, 'sha256': '194aec02e3b9fa313c0ca947ab78a1f50b093661d672695937da503af8aec4bb', 'git_blob': 'ef44cd37d9208def4ec1d4b4d331a4dd48a1ba8e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenUniformNineRunCenter/source.lean.txt', 'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'}, 'original_result_path': 'modules/03-ElevenSixFourteenUniformNineRunCenter/result.json', 'original_result': {'bytes': 9299, 'sha256': '22333a99278fdd6ac219826928742174dcf16ef5f215cea75a024f3641795260', 'git_blob': 'a2b38638c298c86c25dfa5230dd60b3cf7d83b0b'}, 'original_control': {'bytes': 1600721, 'sha256': '766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa', 'git_blob': '3bcb1b1d25e13332334c13fc5d7bd22271fb4109'}, 'full_endpoints': ['P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRunCenter.same_rows_first_four_before_e_center'], 'audit': {'bytes': 2693, 'sha256': '8c338511853d40c3836a31ca919cf338df8a8a67cd29fe6f0971d2181722361b', 'git_blob': 'a73785e3b38e0d87e351e0e936cfd55d50d2f671'}, 'local_source_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRunCenter.lean', 'local_object_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenUniformNineRunCenter.olean'}, 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFour': {'module': 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFour', 'original_index': 4, 'source': {'bytes': 16231, 'sha256': '46b956c071bb7c903b723d68ea3b781d1b4a0dd77fc9c756d20a204718479ca8', 'git_blob': '53c571948c7790ae838ea9b575d2d03fe5c78f6e'}, 'object': {'bytes': 894096, 'sha256': '4624d37f74f05a88a2c209ac46988004c0e5ce6d035a9d295b3fc031faffc68e', 'git_blob': 'a1a029b2c9a09ea075eb2fcf4f742178ee27acfb'}, 'selected_trace': None, 'trace_policy': 'No new prefix trace selected. Selection does not rewrite historical trace status.', 'source_origin': {'ref': '0d5e74d84be5544925449600a3e64e340caf99e3', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineFirstFour.lean.txt'}, 'original_source_authority': {'bytes': 16231, 'sha256': '46b956c071bb7c903b723d68ea3b781d1b4a0dd77fc9c756d20a204718479ca8', 'git_blob': '53c571948c7790ae838ea9b575d2d03fe5c78f6e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1/repaired/ElevenSixFourteenQSixteenFiveNineFirstFour.lean.txt', 'ref': '0d5e74d84be5544925449600a3e64e340caf99e3'}, 'original_result_path': 'modules/04-ElevenSixFourteenQSixteenFiveNineFirstFour/result.json', 'original_result': {'bytes': 19272, 'sha256': 'b6076473a7f6ff293c49aabe0c2e4fa12f790594865b3ab00cb22d73fa2ed02e', 'git_blob': '7ab9d9ea570bd83d0fcccd193f43c033c428602f'}, 'original_control': {'bytes': 1600721, 'sha256': '766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa', 'git_blob': '3bcb1b1d25e13332334c13fc5d7bd22271fb4109'}, 'full_endpoints': ['P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFour.actual196_q_sixteen_five_nine_first_four_before_e_center'], 'audit': {'bytes': 11447, 'sha256': '00114fb6c300c58f2557a31143cc108e490dc0e76a7041a1235c827316af8cb1', 'git_blob': '083ffaace404a2ce41ed074fa0948f62a488f34b'}, 'local_source_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenQSixteenFiveNineFirstFour.lean', 'local_object_path': '/workspace/scratch/ab208c869d0b/research_cache/actual20_r2_local/build_v1/native-attempt-1/work/P196/Direct196Nongrowth/ElevenSixFourteenQSixteenFiveNineFirstFour.olean'}}
ROOT_PREFIX_ADMISSION_PIN = {'bytes': 90485, 'sha256': 'cd23659cf13047c9ec6a025c3ebe819d578da2851dad8d892127275ba0429199', 'git_blob': 'c0b64df5bc70ffe6b71574886aea09ec5d29011e'}
PREFIX_REVIEW_PIN = {'bytes': 586484, 'sha256': '4cde3c3671228b7abaa43ece948046bdde3f563b3a0f365a58d856ef3a982134', 'git_blob': '88adee6fa2734d0d51063bc10dfb95d4584e69b6'}
ORIGINAL_R2_CONTROL_PIN = {'bytes': 1600721, 'sha256': '766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa', 'git_blob': '3bcb1b1d25e13332334c13fc5d7bd22271fb4109'}
SECOND_PREFIX_MODULES = {'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFourQCover': {'module': 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFourQCover', 'original_full20_index': 5, 'original_suffix15_index': 0, 'source': {'bytes': 15865, 'sha256': '03f0dd7b4cc6225d9e71d7778dec1f3ddf4ce056a720985ed4a3ae297b52bcf0', 'git_blob': '0d91b8cbcf0b66f4f5da7afcb4fcb7c2395c92ad'}, 'object': {'bytes': 709792, 'sha256': '810768184bd6c9d2b76b70c7e0623baec4e681b18cf32c7209dc984a87788b24', 'git_blob': '8b030c07910738adfaa10008eecfccdeb37ebc42'}, 'audit': {'bytes': 13928, 'sha256': '97a9b071daa36880cb7e0280d435f90b88a70464bc2a93f19cfaf2ae6ed55e7c', 'git_blob': '1fec5e9d11d23b07305a79f2e3169d154f0c8ee2'}, 'source_origin': {'ref': '03ab88a1a975dde1c055ed7f51e82d6ac28a81e0', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r3/repaired/ElevenSixFourteenQSixteenFiveNineFirstFourQCover.lean.txt'}, 'selected_trace': None, 'trace_policy': 'No new prefix trace selected; nonselection does not assert historical absence.', 'original_result_path': 'modules/00-ElevenSixFourteenQSixteenFiveNineFirstFourQCover/result.json', 'original_result': {'bytes': 22093, 'sha256': 'db92e16f06c6429c7d2f0e2cf1d3f0a34629af280861b71f7948682ee02e20af', 'git_blob': '8a205d7f4f574e072d526dd238712342cbf58c48'}, 'original_control': {'bytes': 1558373, 'sha256': '3550fc73f7caee9ce0e1c34e8acadff88a6ce43a86125ca697e4f7eb4f7dcf70', 'git_blob': '8e50ec422d24fc9b2d384cc661849e76c22639c3'}, 'full_endpoints': ['P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFourQCover.actual196_q_sixteen_five_nine_first_four_next_q_profile'], 'full_endpoint_count': 1}, 'P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition': {'module': 'P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition', 'original_full20_index': 6, 'original_suffix15_index': 1, 'source': {'bytes': 9774, 'sha256': '5ce8a7abdd8e7e3ceec8166e3e37c498a661864c64c47aad6842cd66ca4531cc', 'git_blob': 'ff570d83624f7190c35f39818db9a8523b8f6df6'}, 'object': {'bytes': 1350552, 'sha256': 'd3b7ba612657639394e52f93b97743b2f5fa4e57e146a0a68ced784c8a7368cf', 'git_blob': 'f19ac422b68de79397eea0ae186996c7c6f04431'}, 'audit': {'bytes': 9017, 'sha256': '50e308334c024084b8659e293dd4c6039a43856b843d24ded62cd9675781f43f', 'git_blob': '4d12d298ac4a77f26c5e11162d5f64e8e7fe55bb'}, 'source_origin': {'ref': '18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e', 'path': 'research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1/targets/ElevenSixFourteenUniformFirstFourTransition/source.lean.txt'}, 'selected_trace': None, 'trace_policy': 'No new prefix trace selected; nonselection does not assert historical absence.', 'original_result_path': 'modules/01-ElevenSixFourteenUniformFirstFourTransition/result.json', 'original_result': {'bytes': 16434, 'sha256': '4579fd31da24430b5b897e95bc808246d07a412cadb0270aa3bc86991b4ad174', 'git_blob': 'c537c2843c4147446efb130f0250468e53697b8b'}, 'original_control': {'bytes': 1558373, 'sha256': '3550fc73f7caee9ce0e1c34e8acadff88a6ce43a86125ca697e4f7eb4f7dcf70', 'git_blob': '8e50ec422d24fc9b2d384cc661849e76c22639c3'}, 'full_endpoints': ['P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition.same_rows_first_four_phase', 'P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition.same_rows_nine_run_or_first_four_with_phase'], 'full_endpoint_count': 2}}
SECOND_PREFIX_PIN = {'bytes': 3083679, 'sha256': '8ab36391d4340deb72e6fd2add9549bb08a76b8108f58f3d2d6a61db07e8c694', 'git_blob': '1dccc489749bc235415134e9a73837e4a7ce3216'}
ROOT_PREFIX2_ADMISSION_PIN = {'bytes': 59782, 'sha256': 'e793f835ac30c97e92fdc383e5fe269b037bacba55d71e6ace272bb73363f86f', 'git_blob': 'adbaf42d3114cfb693889c81e087f333453b7831'}
PREFIX2_REVIEW_PIN = {'bytes': 850329, 'sha256': '5d99c08aca0a9bf07874feeb7880f0f454013853b90132faaf08b2c046ff3c02', 'git_blob': '6997ac91d53732c3f42244e08f60a846b438fc95'}
PREFIX2_ADMISSION_FIELDS = [[['schema'], 'p196-root-hosted-suffix15-prefix2-admission-v1'], [['status'], 'ACCEPTED_ORIGINAL_PREFIX2_FULL3_SIX_STAGES'], [['authority'], '/root Serotine334 continuing129/R91'], [['accepted_module_count'], 2], [['accepted_full_endpoint_count'], 3], [['successful_original_stage_count'], 6], [['aggregate_original_native'], 7], [['old_native'], 0], [['scope'], {'scoped_lane_before': 203, 'scoped_lane_after': 205, 'old_before': 62, 'old_selected_files_before': 129, 'old_after': 64, 'old_selected_files_after': 133, 'remaining_modules': 13, 'remaining_full_endpoints': 14, 'max_new_native': 39, 'project_closure': 77}], [['independent_original_review'], {'bytes': 850329, 'sha256': '5d99c08aca0a9bf07874feeb7880f0f454013853b90132faaf08b2c046ff3c02', 'git_blob': '6997ac91d53732c3f42244e08f60a846b438fc95'}], [['root_whole_report_replay'], {'schema': 'p196-suffix15-prefix2-data-reproduction-v1', 'status': 'PASS_WHOLE_REPORT_BYTE_EXACT', 'report': {'bytes': 850329, 'sha256': '5d99c08aca0a9bf07874feeb7880f0f454013853b90132faaf08b2c046ff3c02', 'git_blob': '6997ac91d53732c3f42244e08f60a846b438fc95'}, 'check_count': 4764, 'findings_count': 25, 'native_processes': 0, 'provider_original_requests': 0, 'fresh_binary_reads': 0, 'network_requests': 0, 'ref_actions': 0}], [['actual_object_publication'], True], [['object_publication_from_actual_original_bytes'], True], [['original_provider_counters'], {'zip_acquisitions': 1, 'log_acquisitions': 0, 'closed': True}]]
PREFIX2_REVIEW_FIELDS = [[['schema'], 'p196-independent-hosted-suffix15-original-prefix2-review-v1'], [['status'], 'PASS_ORIGINAL_PREFIX_TWO_FULL_THREE_PENDING_ROOT_ADMISSION'], [['correction_required'], False], [['check_count'], 4764], [['proposed_module_count'], 2], [['proposed_full_endpoint_count'], 3], [['proposed_original_stage_count'], 6], [['old_native_processes'], 0], [['root_final_admission_required'], True]]
ORIGINAL_SUFFIX15_CONTROL_PIN = {'bytes': 1558373, 'sha256': '3550fc73f7caee9ce0e1c34e8acadff88a6ce43a86125ca697e4f7eb4f7dcf70', 'git_blob': '8e50ec422d24fc9b2d384cc661849e76c22639c3'}
ORIGINAL_SUFFIX15_SCOPE = {'new_modules': 15, 'full_endpoints': 17, 'new_native_stages': 45, 'old_modules': 62, 'old_selected_files': 129, 'old_native_stages': 0, 'project_closure': 77}
SOURCE_REPAIR_BINDING_PIN = {'bytes': 237558, 'sha256': '8e88a528ecd0f4c2af3cde7a1b2315cd4b4320528878b5d71494fcda454c160a', 'git_blob': 'a2239d9c9771d1abd58d716d30733fc6cdc7b4e1'}
SOURCE_REPAIR_PACKET_PIN = {'bytes': 187393, 'sha256': 'cf561a4213865608025a23272124fcb8affe2faaa1e9fe2ab2849e4301fa16ae', 'git_blob': 'bb51b0dff472e7d3a11ba922a3c83312cca0221a'}
SOURCE_REPAIR_REVIEW_PIN = {'bytes': 33409, 'sha256': 'eea2294047ac07598c226b5f86b822e1522797ed28f75c1a4bdc4db7b7ce7d2c', 'git_blob': '6bac4f9d0e428e4f629d724f40c1f37b205ac9b0'}
SOURCE_REPAIR_REVIEW_FIELDS = [[['schema'], 'p196-independent-after-first-four-r4-source-review-v1'], [['status'], 'PASS_EXACT_OBSERVED_SEVEN_BYTE_PROOF_REPAIR_NO_NATIVE'], [['module'], 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour'], [['source'], {'bytes': 25047, 'sha256': '95f107279f8a515d045d19c231ae00eaa3e613ebb6cb3e9ce37d394e916be064', 'git_blob': 'b22f7e08e45d0496f355b0b35c9ef734ed648f19'}], [['audit'], {'bytes': 9712, 'sha256': 'd46a12a41eb165c85b6ef4900e128ecc033d36e7e30824a045e04b05be3ae67a', 'git_blob': 'c9c7ea486c33587bb2701d37604410de509751c2'}], [['packet'], {'bytes': 187393, 'sha256': 'cf561a4213865608025a23272124fcb8affe2faaa1e9fe2ab2849e4301fa16ae', 'git_blob': 'bb51b0dff472e7d3a11ba922a3c83312cca0221a'}], [['full_endpoints'], 2], [['correction_required'], False], [['check_count'], 89], [['native_processes'], 0], [['new_acceptance'], False]]
HISTORY_FILES = {'history/hosted_suffix15/frozen_input_binding.py': {'bytes': 68764, 'sha256': '662297666b81608a52b5087945ede6ba915fe25b8607ba0f5b1aa702f264ddaf', 'git_blob': 'b435c9c7f69ea08d299c233c54da842baf00bd21'}, 'history/hosted_suffix15/prepare_actual_paired.py': {'bytes': 4466, 'sha256': 'f8cdb1d0f147281f1ee39b37a1036cacbd542f50318dc00d6b6008018ba7744c', 'git_blob': '09a9c0d4ee03c5866c515d5761e9e86b652edf7c'}, 'history/hosted_suffix15/actual_paired_gate.py': {'bytes': 14255, 'sha256': '51cedf92bb9ba76c5d1be380731550bc2f0a3bf1e307691c3663cef835ecaa40', 'git_blob': '1ecdd947a7a7e1f3dc444ccaf2e28dbbfa699553'}, 'history/hosted_suffix15/archive_inventory.py': {'bytes': 5487, 'sha256': 'd9eda590b4b50f846ff9967b7f43b35b12e57460f6e9ea32a568f7ce86c0d928', 'git_blob': '5605fcceb029f88614cd37a0e4398922ef40d403'}, 'history/hosted_suffix15/save_job_outcomes.py': {'bytes': 1780, 'sha256': '2e247d73ee28db6818b942eb298cae6de03777e20f20d10affcd7ce766b05e02', 'git_blob': '640912a5b3089cd1b265a5b8c8f784aca18abac5'}, 'history/hosted_suffix15/workflow.template.yml': {'bytes': 5326, 'sha256': '703d698a434fb724f2f8a33c275f1c5d046ad98f5372601bb8edf825cec32a1c', 'git_blob': 'cd1be29108e825aa4f94fe85aa174f493064a6a2'}, 'history/hosted_suffix15/provenance/NEW20_FULL22_PLAN.json': {'bytes': 2442297, 'sha256': '3a18a9069bd6dc3740711a95aa3c79f4e6a4293c2d5004bd04ff063dd995165b', 'git_blob': '2be18015c114c475b56765b90180b8294ec17071'}, 'history/hosted_suffix15/provenance/BUNDLE_ORIGIN.json': {'bytes': 85623, 'sha256': '9a71952a911872a52d47283ca504386bdf4473cb07720bb473fa9894d83ad444', 'git_blob': '5aee980a98724ec9c8fa03f47d581e89b3b23305'}, 'history/hosted_suffix15/targets/ElevenSixFourteenAfterFirstFour/source.lean.txt': {'bytes': 25054, 'sha256': '8f9a5c3d3ac748eaf75817b43b20da2f07b1cd06d604c345d4b701d172c92af9', 'git_blob': '6bd35b599547de62b74c0cf0b39e422f35e4f7b2'}, 'history/hosted_suffix15/payload_manifest.json': {'bytes': 52026, 'sha256': '630c364d6d19b3b157693926095a2f5929683818709eb09b7e910626f08eeff8', 'git_blob': 'bcd354adff4b8fa31cb068f96a64e8b8381cc806'}}
ALL_PREFIX_MODULES = {**PREFIX_MODULES, **SECOND_PREFIX_MODULES}
DOCUMENTS = {
    "ACCEPTED_HOSTED_PREFIX2.json": SECOND_PREFIX_PIN,
    "SOURCE_REPAIR_R4.json": SOURCE_REPAIR_BINDING_PIN,
    "ACCEPTED_LOCAL_PREFIX5.json": PREFIX_PIN,
    "NEW20_FULL22_PLAN.json": PLAN_PIN,
    "ACCEPTED_OLD57_INPUTS.json": OLD_PIN,
    "ROOT_INPUT_CHECKS.json": CHECKS_PIN,
    "CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json": API_PIN,
}
SCOPE = {'new_modules': 13, 'full_endpoints': 14, 'new_native_stages': 39, 'old_modules': 64, 'old_selected_files': 133, 'old_native_stages': 0, 'project_closure': 77}
HELPERS = {
    "successor_gate.py": "1168180f307e7f4dd05e81a8a07198923e75fbac",
    "lean_source.py": "e5be91155c1263d12742047dee17bfc1a831b411",
    "consumer_runtime_hydrate.py": "c8523ab3ec2d26bc584ef08ac2f0432c52f46970",
}
CODE_FILES = {"successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py",
              "frozen_input_binding.py", "prepare_actual_paired.py", "actual_paired_gate.py",
              "archive_inventory.py", "save_job_outcomes.py"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dumps(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def core_pin(row):
    return {key: row[key] for key in ("bytes", "sha256", "git_blob")}


def valid_pin(row):
    require(isinstance(row["bytes"], int) and row["bytes"] >= 0, "Invalid pinned length")
    require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None, "Invalid SHA256")
    require(re.fullmatch(r"[0-9a-f]{40}", row["git_blob"]) is not None, "Invalid Git blob")
    return core_pin(row)


def relative(name):
    path = PurePosixPath(name)
    require(isinstance(name, str) and path.parts and not path.is_absolute()
            and "\\" not in name and path.as_posix() == name
            and all(part not in {".", "..", ""} for part in path.parts), "Unsafe relative path")
    return path


def ordinary(path):
    path = Path(path).absolute()
    require(not any(p.is_symlink() for p in [path, *path.parents]), "Symlink rejected: " + str(path))
    require(path.is_file(), "Required ordinary file absent: " + str(path))
    return path


def file_pin(path):
    path = ordinary(path)
    size = path.stat().st_size
    sha = hashlib.sha256()
    blob = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count = 0
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            count += len(block)
            sha.update(block)
            blob.update(block)
    require(count == size, "File size changed during hashing")
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": blob.hexdigest()}


def exact(path, expected):
    raw = ordinary(path).read_bytes()
    require(pin(raw) == core_pin(expected), "Exact text identity differs: " + str(path))
    return raw


def ordered_files(rows):
    # Match Python Path ordering, including directory-component boundaries.
    return {name: rows[name] for name in sorted(rows, key=lambda name: tuple(relative(name).parts))}


def members(root):
    root = Path(root).absolute()
    require(root.is_dir() and not any(p.is_symlink() for p in [root, *root.parents]), "Unsafe root")
    result = set()
    for path in root.rglob("*"):
        require(not path.is_symlink(), "Symlink rejected: " + str(path))
        mode = path.stat().st_mode
        require(stat.S_ISDIR(mode) or stat.S_ISREG(mode), "Special file rejected")
        if stat.S_ISREG(mode):
            name = path.relative_to(root).as_posix()
            relative(name)
            result.add(name)
    return result


def validate_payload(root, expected_manifest):
    raw = ordinary(Path(root) / "payload_manifest.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected_manifest, "Payload manifest differs")
    manifest = json.loads(raw)
    require(manifest["schema"] == "p196-actual20-strict-payload-v1"
            and manifest["canonical_commit"] == CANONICAL and manifest["scope"] == SCOPE,
            "Payload authority or scope differs")
    require(members(root) == set(manifest["files"]) | {"payload_manifest.json"},
            "Strict payload membership differs; review metadata belongs outside payload")
    for name, expected in manifest["files"].items():
        relative(name)
        require(file_pin(Path(root) / name) == valid_pin(expected), "Payload bytes differ: " + name)
    return manifest, raw


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_context(root):
    root = Path(root)
    data = {name: json.loads(exact(root / "provenance" / name, expected))
            for name, expected in DOCUMENTS.items()}
    origin = json.loads(ordinary(root / "provenance/BUNDLE_ORIGIN.json").read_bytes())
    require(origin["canonical_commit"] == CANONICAL
            and origin["canonical_directory"] == CANONICAL_DIRECTORY
            and origin["new_plan"] == PLAN_PIN and origin["old_inputs"] == OLD_PIN,
            "Frozen local bundle origin differs")
    for name in ["RUNTIME_AUTHORITY.json", "AUDIT_RENDER_ORDERS.json"]:
        data[name] = json.loads(exact(root / "provenance" / name, origin["files"][name]))
    for name, blob in HELPERS.items():
        expected = origin["files"]["helpers/" + name]
        require(expected["git_blob"] == blob, "Immutable helper authority differs")
        exact(root / name, expected)
    data["BUNDLE_ORIGIN.json"] = origin
    validate_local_prefix(data)
    validate_hosted_prefix2(data)
    validate_observed_source_repair(data)
    return data


def validate_local_prefix(context):
    """Validate exact Root-admitted original5 records; no native or provider calls."""
    prefix = context["ACCEPTED_LOCAL_PREFIX5.json"]
    require(prefix["status"] == "ROOT_ADMITTED_LOCAL_PREFIX5"
            and prefix["root_admission_required_before_freeze"] is False,
            "Root final prefix admission is required")
    require(pin(prefix["root_admission"]["content"].encode()) == ROOT_PREFIX_ADMISSION_PIN
            and prefix["root_admission"]["pin"] == ROOT_PREFIX_ADMISSION_PIN,
            "Genuine Root prefix admission bytes differ")
    require(pin(prefix["independent_original_review"]["content"].encode()) == PREFIX_REVIEW_PIN
            and prefix["independent_original_review"]["pin"] == PREFIX_REVIEW_PIN,
            "Independent original prefix review differs")
    admission = json.loads(prefix["root_admission"]["content"])
    review = json.loads(prefix["independent_original_review"]["content"])
    require(admission["schema"] == "p196-root-original-prefix5-acceptance-v1"
            and admission["status"] == "ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL5TYPE_AXIOM"
            and admission["authority"] == "Root129"
            and admission["accepted_module_count"] == admission["accepted_full_endpoint_count"] == 5
            and admission["accepted_original_stage_count"] == 15
            and admission["scope"]["old_native_stages"] == 0,
            "Final Root original-prefix authority differs")
    require(core_pin(admission["independent_validation"]["report"]) == PREFIX_REVIEW_PIN
            and admission["root_actual_replay"]["full_report_byte_exact"] is True
            and review["root_admission_granted_by_this_report"] is False
            and review["check_count"] == len(review["checks"]) == 1757
            and all(item["passed"] is True for item in review["checks"]),
            "Distinct original peer review and Root final admission differ")
    require([item["module"] for item in admission["accepted_modules"]] == list(PREFIX_MODULES)
            and admission["original_control"] == ORIGINAL_R2_CONTROL_PIN
            and admission["original_identity"]["aggregate_status"] == "FAILED"
            and admission["scope"]["failed_sixth_excluded"] is True
            and admission["scope"]["later14_unattempted"] is True,
            "Original failed batch and exact accepted boundary differ")
    require(prefix["modules"] == PREFIX_MODULES
            and prefix["completed_order"] == list(PREFIX_MODULES)
            and len(PREFIX_MODULES) == 5,
            "Exact completed first5 descriptors differ")
    plan = context["NEW20_FULL22_PLAN.json"]
    require(prefix["original_order"] == plan["new_order"]
            and prefix["completed_order"] == plan["new_order"][:5]
            and prefix["remaining_order"] == plan["new_order"][5:]
            and prefix["original_control"] == ORIGINAL_R2_CONTROL_PIN,
            "Original full20/full22 ordering and control differ")
    require(prefix["original_old_order"] == context["ACCEPTED_OLD57_INPUTS.json"]["old_order"],
            "Original old57 context differs")
    for path, item in prefix["files"].items():
        relative(path)
        require(pin(item["content"].encode()) == core_pin(item),
                "Preserved original prefix text differs: " + path)
    result = json.loads(prefix["files"]["result.json"]["content"])
    require(result["status"] == "FAILED" and len(result["accepted_modules"]) == 5
            and result["failed_module"] == plan["new_order"][5]
            and result["new_order"] == plan["new_order"]
            and result["native_processes"] == 16 and result["old_native_stages"] == 0,
            "Original failed batch/prefix status differs")
    for index, module in enumerate(prefix["completed_order"]):
        descriptor = PREFIX_MODULES[module]
        row = plan["modules"][index]
        admitted = admission["accepted_modules"][index]
        require(all(core_pin(admitted[field]) == descriptor[field] for field in ["source", "audit", "object"])
                and admitted["object"]["remote_git_blob_created"] is True,
                "Root admitted source/audit/object differs")
        item = result["accepted_modules"][index]
        raw = prefix["files"][descriptor["original_result_path"]]["content"]
        original = json.loads(raw)
        require(item["module"] == module == row["module"]
                and pin(raw.encode()) == descriptor["original_result"]
                and hashlib.sha256(raw.encode()).hexdigest() == item["result_sha256"],
                "Original prefix module result identity differs")
        require(original["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and original["native_processes"] == 3
                and original["dependency_compilations"] == original["dependency_replays"] == 0
                and original["endpoints"] == row["endpoints"] == descriptor["full_endpoints"]
                and original["full_type_examples"] == row["full_endpoint_count"] == 1,
                "Original strict full1 prefix result differs")
        require(core_pin(row["source"]) == descriptor["source"]
                and original["source_sha256"] == descriptor["source"]["sha256"]
                and original["object_sha256"] == descriptor["object"]["sha256"]
                and original["object_bytes"] == descriptor["object"]["bytes"]
                and original["audit_sha256"] == descriptor["audit"]["sha256"],
                "Original source/audit/object pins differ")
        require(list(original["axioms"]) == row["endpoints"]
                and all(values == ["propext", "Classical.choice", "Quot.sound"]
                        for values in original["axioms"].values()),
                "Original full endpoint axiom sets differ")
        require([x["stage"] for x in original["records"]] == ["compile", "replay", "audit"],
                "All three original stages required")
        directory = str(Path(descriptor["original_result_path"]).parent)
        for record in original["records"]:
            stem = directory + "/evidence/" + record["stage"]
            receipt = json.loads(prefix["files"][stem + ".json"]["content"])
            log = prefix["files"][stem + ".log"]["content"].encode()
            require(receipt == record and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["source_sha256"] == descriptor["source"]["sha256"]
                    and record["object_sha256"] == descriptor["object"]["sha256"]
                    and hashlib.sha256(log).hexdigest() == record["log_sha256"],
                    "Original stage/log/same-object binding differs")
    return prefix


def validate_hosted_prefix2(context):
    """Copy-only validation of the exact separately Root-admitted original two."""
    prefix = context["ACCEPTED_HOSTED_PREFIX2.json"]
    require(prefix["status"] == "ROOT_ADMITTED_HOSTED_PREFIX2"
            and prefix["root_admission_required_before_freeze"] is False,
            "Genuine Root final prefix2 admission required")
    require(pin(prefix["root_admission"]["content"].encode()) == ROOT_PREFIX2_ADMISSION_PIN
            and prefix["root_admission"]["pin"] == ROOT_PREFIX2_ADMISSION_PIN,
            "Root prefix2 admission bytes differ")
    require(pin(prefix["independent_original_review"]["content"].encode()) == PREFIX2_REVIEW_PIN
            and prefix["independent_original_review"]["pin"] == PREFIX2_REVIEW_PIN,
            "Independent prefix2 original review bytes differ")
    admission = json.loads(prefix["root_admission"]["content"])
    for field_path, expected in PREFIX2_ADMISSION_FIELDS:
        value = admission
        for key in field_path:
            value = value[key]
        require(value == expected, "Root prefix2 admission field differs: " + ".".join(map(str, field_path)))
    review = json.loads(prefix["independent_original_review"]["content"])
    require(review["check_count"] == len(review["checks"]) == 4764
            and all(item["passed"] is True for item in review["checks"])
            and review["proposed_module_count"] == 2
            and review["proposed_full_endpoint_count"] == 3
            and review["proposed_original_stage_count"] == 6
            and review["old_native_processes"] == 0
            and review["root_final_admission_required"] is True,
            "Actual independent full prefix2 original review differs")
    for field_path, expected in PREFIX2_REVIEW_FIELDS:
        value = review
        for key in field_path:
            value = value[key]
        require(value == expected, "Independent prefix2 review field differs: " + ".".join(map(str, field_path)))
    require(prefix["modules"] == SECOND_PREFIX_MODULES
            and prefix["completed_order"] == list(SECOND_PREFIX_MODULES)
            and len(SECOND_PREFIX_MODULES) == 2,
            "Only exact original first2 may join copied suppliers")
    plan = context["NEW20_FULL22_PLAN.json"]
    require(prefix["original_full20_order"] == plan["new_order"]
            and prefix["original_suffix15_order"] == plan["new_order"][5:]
            and prefix["completed_order"] == plan["new_order"][5:7]
            and prefix["remaining_order"] == plan["new_order"][7:]
            and prefix["original_control"] == ORIGINAL_SUFFIX15_CONTROL_PIN,
            "Original full20/full22 and suffix15/full17 context differ")
    for name, item in prefix["files"].items():
        relative(name)
        require(pin(item["content"].encode()) == core_pin(item),
                "Exact original prefix2 text differs: " + name)
    original_control_raw = prefix["files"]["run/control.json"]["content"]
    require(pin(original_control_raw.encode()) == ORIGINAL_SUFFIX15_CONTROL_PIN,
            "Original suffix15 control raw bytes differ")
    original_control = json.loads(original_control_raw)
    require(original_control["new_order"] == prefix["original_suffix15_order"]
            and original_control["scope"] == ORIGINAL_SUFFIX15_SCOPE
            and original_control["old_order"] == prefix["original_old62_order"]
            and original_control["dependency_compilations"] == original_control["dependency_replays"]
                == original_control["dependency_audits"] == 0,
            "Original suffix15/old62 control differs")
    result = json.loads(prefix["files"]["run/result.json"]["content"])
    require(result["status"] == "FAILED" and len(result["accepted_modules"]) == 2
            and result["failed_module"] == plan["new_order"][7]
            and result["new_order"] == plan["new_order"][5:]
            and result["native_processes"] == 7 and result["old_native_stages"] == 0,
            "Original failed-third boundary differs")
    require(result["source_commit"] == prefix["original_identity"]["candidate"]
            and result["workflow_run"] == prefix["original_identity"]["run"]
            and result["workflow_attempt"] == "1"
            and result["execution_environment"] == "ROOT_OWNED_GITHUB_ACTIONS",
            "Original provider identity differs")
    require(prefix["original_old62_order"] ==
            context["ACCEPTED_OLD57_INPUTS.json"]["old_order"] + list(PREFIX_MODULES),
            "Old62 original context differs")
    for index, module in enumerate(prefix["completed_order"]):
        descriptor = SECOND_PREFIX_MODULES[module]
        row = plan["modules"][index + 5]
        original_row = original_control["modules"][index]
        item = result["accepted_modules"][index]
        raw = prefix["files"]["run/" + descriptor["original_result_path"]]["content"]
        original = json.loads(raw)
        require(pin(raw.encode()) == descriptor["original_result"]
                and item["result_sha256"] == descriptor["original_result"]["sha256"],
                "Original prefix2 result raw pin differs")
        require(original["module"] == row["module"] == original_row["module"] == module
                and original["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and original["native_processes"] == 3
                and original["dependency_compilations"] == original["dependency_replays"] == 0,
                "Original prefix2 successful module identity differs")
        require(core_pin(row["source"]) == descriptor["source"]
                and original["source_sha256"] == original_row["source_sha256"] == descriptor["source"]["sha256"]
                and original["audit_sha256"] == descriptor["audit"]["sha256"]
                and original["object_sha256"] == descriptor["object"]["sha256"]
                and original["object_bytes"] == descriptor["object"]["bytes"],
                "Original prefix2 source/audit/same-object pins differ")
        require(original["endpoints"] == row["endpoints"] == descriptor["full_endpoints"]
                and original["full_type_examples"] == row["full_endpoint_count"] == descriptor["full_endpoint_count"]
                and original["explicit_type_examples"] == original_row["type_examples"],
                "Original prefix2 full1/full2 intended types differ")
        require(set(original["axioms"]) == set(row["endpoints"])
                and all(set(values) <= {"propext", "Classical.choice", "Quot.sound"}
                        for values in original["axioms"].values()),
                "Original prefix2 endpoint axioms differ")
        require([record["stage"] for record in original["records"]] == ["compile", "replay", "audit"],
                "Original prefix2 all three stages required")
        directory = str(Path(descriptor["original_result_path"]).parent)
        for record in original["records"]:
            stem = "run/" + directory + "/evidence/" + record["stage"]
            receipt = json.loads(prefix["files"][stem + ".json"]["content"])
            log = prefix["files"][stem + ".log"]["content"].encode()
            require(receipt == record and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["source_sha256"] == descriptor["source"]["sha256"]
                    and record["object_sha256"] == descriptor["object"]["sha256"]
                    and hashlib.sha256(log).hexdigest() == record["log_sha256"],
                    "Original prefix2 receipt/log/same-object binding differs")
    return prefix


def validate_observed_source_repair(context):
    """Bind only the observed seven-byte R4 correction; all types remain original."""
    repair = context["SOURCE_REPAIR_R4.json"]
    require(repair["status"] == "INDEPENDENTLY_REVIEWED_SOURCE_REPAIR_NATIVE_PENDING"
            and pin(repair["packet"]["content"].encode()) == SOURCE_REPAIR_PACKET_PIN
            and pin(repair["independent_review"]["content"].encode()) == SOURCE_REPAIR_REVIEW_PIN,
            "Observed source repair packet/review authority differs")
    packet = json.loads(repair["packet"]["content"])
    before = packet["files"]["original/source.lean.txt"]["content"]
    after = packet["files"]["ElevenSixFourteenAfterFirstFour.r4.lean.txt"]["content"]
    delta = json.loads(packet["files"]["REPAIR.json"]["content"])
    require(len(delta["edits"]) == 1
            and delta["edits"][0]["before"] == "  have hPrev : z-1=j := by dsimp [z]; omega\n"
            and delta["edits"][0]["after"] == "  have hPrev : z-1=j := by dsimp [z]\n"
            and before.count(delta["edits"][0]["before"]) == 1
            and before.replace(delta["edits"][0]["before"], delta["edits"][0]["after"], 1) == after
            and len(before.encode()) - len(after.encode()) == 7,
            "Only observed redundant tactic deletion is authorized")
    binding = CURRENT_SOURCE_BINDINGS[delta["module"]]
    require(pin(before.encode()) == core_pin(binding["prior_r3_current"])
            and pin(after.encode()) == core_pin(binding["current"])
            and repair["current_source_origin"] == {
                "ref": binding["current"]["ref"], "path": binding["current"]["path"]},
            "Actual original/current source authority differs")
    require(packet["audit"] == core_pin(context["NEW20_FULL22_PLAN.json"]["modules"][7]["audit"]),
            "Original full2 audit changed")
    review = json.loads(repair["independent_review"]["content"])
    require(review["check_count"] == len(review["checks"])
            and all(item["passed"] is True for item in review["checks"]),
            "Every independent R4 source check must pass")
    for field_path, expected in SOURCE_REPAIR_REVIEW_FIELDS:
        value = review
        for key in field_path:
            value = value[key]
        require(value == expected, "Independent R4 review field differs: " + ".".join(map(str, field_path)))
    return repair


def selected_files(old):
    result = {}
    for module in old["old_order"]:
        row = old["modules"][module]
        require(row["module"] == module, "Old module record key differs")
        for field, suffix in [("source", ".lean"), ("object", ".olean")]:
            expected = valid_pin(row[field])
            name = "work/" + module.replace(".", "/") + suffix
            require(name not in result, "Duplicate selected old path")
            result[name] = expected
        trace = row["selected_trace"]
        if trace is not None:
            result["work/" + module.replace(".", "/") + ".trace"] = valid_pin(trace)
    require(len(result) == 119 and sum(name.endswith(".trace") for name in result) == 5,
            "Exactly 57 source/object pairs and five selected traces required")
    require(not set(ALL_PREFIX_MODULES) & set(old["old_order"]), "Prefix/base old scope overlaps")
    for module, row in ALL_PREFIX_MODULES.items():
        require(row["selected_trace"] is None, "No additional prefix trace selected")
        for field, suffix in [("source", ".lean"), ("object", ".olean")]:
            name = "work/" + module.replace(".", "/") + suffix
            require(name not in result, "Prefix copy path collision")
            result[name] = valid_pin(row[field])
    require(len(result) == 133, "Exact old64/133 selected files required")
    return ordered_files(result)


def required_payload_files(context):
    names = set(selected_files(context["ACCEPTED_OLD57_INPUTS.json"])) | CODE_FILES
    names |= {"provenance/" + name for name in DOCUMENTS}
    names |= {"provenance/" + name for name in ["BUNDLE_ORIGIN.json", "RUNTIME_AUTHORITY.json", "AUDIT_RENDER_ORDERS.json"]}
    names |= {"history/physical_four_gate.py", "LOCAL_PLATFORM.json"} | set(HISTORY_FILES)
    for row in context["NEW20_FULL22_PLAN.json"]["modules"]:
        prefix = "targets/" + row["module"].rsplit(".", 1)[1] + "/"
        names |= {prefix + name for name in ["source.lean.txt", "ImportedAudit.lean.txt", "ENDPOINTS.json"]}
    require(len(names) == 223, "Fixed local suffix13 payload shape differs")
    return names


def expected_audit(meta):
    return (meta["audit_header"] + "\n".join(meta["type_examples"]) + "\n"
            + "".join("#print axioms " + name + "\n" for name in meta["endpoints"])).encode()


def validate_texts(root, context):
    root = Path(root)
    plan, old = context["NEW20_FULL22_PLAN.json"], context["ACCEPTED_OLD57_INPUTS.json"]
    checks, api = context["ROOT_INPUT_CHECKS.json"], context["CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json"]
    require(plan["schema"] == "P196_ACTUAL20_FULL22_MINIMAL_OLD57_PLAN_V1"
            and old["schema"] == "P196_ACTUAL20_CURRENT_ACCEPTED_OLD57_V1", "Frozen input schemas differ")
    require(plan["authority_commit"] == old["authority_commit"] == "685ab527c7d56dd810724fed04f89b52c0bc4db5",
            "Original plan authority differs")
    require(plan["new_modules"] == 20 and plan["full_endpoints"] == 22
            and plan["new_native_stages"] == 60 and plan["old_modules"] == 57
            and plan["old_native_stages"] == old["old_native_processes"] == 0
            and plan["project_closure"] == old["project_closure_count"] == 77
            and plan["old_selected_copied_files"] == 119, "Exact frozen scope differs")
    require(plan["new_order"] == old["new_order"] and plan["old_order"] == old["old_order"], "Order differs")
    new_order, old_order = plan["new_order"], plan["old_order"]
    require(len(new_order) == len(set(new_order)) == 20 and len(old_order) == len(set(old_order)) == 57
            and not set(new_order) & set(old_order), "New/old scope overlap or duplicates")
    require(set(old["modules"]) == set(old["imports"]) == set(old_order), "Old inventory keys differ")
    require(plan["old_inputs"] == OLD_PIN and plan["source_api_bindings"] == old["api_bindings"] == API_PIN,
            "Actual current API and old-input bindings differ")
    require(checks["status"] == "PASS_DATA_ONLY" and checks["old57_whole_source_hashes_checked"] is True
            and checks["all57_original_object_git_locators_bound"] is True
            and checks["new_native_processes"] == checks["old_native_processes"] == 0,
            "Root frozen-input checks differ")
    require([row["module"] for row in checks["checks"]] == new_order
            and all(all(row[key] is True for key in ["literal_dependencies_precede", "complete_endpoint_metadata", "source_inventory_exact"])
                    for row in checks["checks"]), "Root source inventory checks differ")
    require(api["status"] == "PASS_ELEVEN_DIRECT_ACCEPTED_IMPORT_INTERFACES"
            and api["actual_source_nodes"] == 20 and api["direct_accepted_imports"] == len(api["bindings"]) == 11,
            "Current accepted API binding context differs")
    trace_policy = old["trace_policy"]
    require(trace_policy == checks["old_trace_policy"], "Selected-trace policy changed")
    selected = selected_files(old)
    policy = load_module("actual20_canonical_source_policy", root / "lean_source.py")
    helper = load_module("actual20_unchanged_native_helper", root / "successor_gate.py")
    require(helper.NATIVE_PROCESSES == 0 and helper.MEMORY == 8 * 1024**3
            and helper.SECONDS == 1200, "Native helper limits or import side effects differ")
    all_sources, rows, endpoints, available = {}, [], [], set(old_order)
    for module in old_order:
        record = old["modules"][module]
        source = exact(root / ("work/" + module.replace(".", "/") + ".lean"), record["source"])
        require([name for name in policy.imports(source.decode()) if name.startswith("P196.")] == old["imports"][module],
                "Pinned old project imports differ: " + module)
        require(record["source_readback"] == core_pin(record["source"]), "Root old-source readback differs")
        if record.get("acceptance") is not None:
            require(re.fullmatch(r"[0-9a-f]{40}", record["acceptance"]) is not None, "Root acceptance locator malformed")
        else:
            require(record.get("status", "").startswith("ACCEPTED") and record.get("accepted_key")
                    and record.get("report") and (record.get("carrier") or record.get("copy_receipt")),
                    "Original accepted context absent")
        all_sources[module] = source
    require(sum(old["modules"][name]["source"]["bytes"] for name in old_order) == old["source_bytes"] == 965614
            and sum(old["modules"][name]["object"]["bytes"] for name in old_order) == old["object_bytes"] == 99648408,
            "Original selected source/object totals differ")
    orders = context["AUDIT_RENDER_ORDERS.json"]
    require([r["module"] for r in orders] == new_order
            and all(r["order"] == "examples_then_queries" for r in orders), "Original audit render order differs")
    for index, row in enumerate(plan["modules"]):
        module = row["module"]
        require(row["index"] == index and module == new_order[index], "Target order differs")
        stem = module.rsplit(".", 1)[1]
        prefix = "targets/" + stem + "/"
        current = CURRENT_SOURCE_BINDINGS[module]
        require(plan["source_revision"]["source_bindings"] == CURRENT_SOURCE_BINDINGS,
                "Authenticated source-revision map differs")
        require(row["source"] == current["current"]
                and row["selected_source_authority"] == {"ref": current["current"]["ref"], "path": current["current"]["path"]}
                and row["original_source_authority"] == current["original_source_authority"],
                "Actual current source owner, path, or original authority differs")
        require(context["BUNDLE_ORIGIN.json"]["source_revision"]["source_bindings"] == CURRENT_SOURCE_BINDINGS,
                "Bundle source-revision map differs")
        require(context["BUNDLE_ORIGIN.json"]["files"][prefix + "source.lean.txt"] == core_pin(current["current"]),
                "Current source body inventory differs")
        for field, name in [("audit", "ImportedAudit.lean.txt"), ("endpoints_file", "ENDPOINTS.json")]:
            require(row[field]["path"] == CANONICAL_DIRECTORY + "/" + prefix + name, "Canonical target path differs")
            require(context["BUNDLE_ORIGIN.json"]["files"][prefix + name] == core_pin(row[field]), "Root body inventory differs")
        source = exact(root / (prefix + "source.lean.txt"), row["source"])
        audit = exact(root / (prefix + "ImportedAudit.lean.txt"), row["audit"])
        meta = json.loads(exact(root / (prefix + "ENDPOINTS.json"), row["endpoints_file"]))
        require(meta["module"] == module and meta["endpoints"] == row["endpoints"], "Current endpoint metadata differs")
        if "source" in meta:
            require(core_pin(meta["source"]) == core_pin(current["original"]),
                    "Preserved endpoint metadata must bind the original source pin")
        count = row["full_endpoint_count"]
        require(count in {1, 2} and len(meta["endpoints"]) == len(meta["type_examples"]) == count == orders[index]["count"],
                "Complete full endpoint count differs")
        require(expected_audit(meta) == audit, "Unchanged original full audit render differs: " + module)
        helper.validate_source(source, policy, row["literal_imports"])
        helper.validate_source(audit, policy, [module])
        require(sum(line == "example" or line.startswith("example ") or line.startswith("example:")
                    for line in policy.strip(audit.decode()).splitlines()) == count, "Literal intended-type examples differ")
        require({name for name in row["literal_imports"] if name.startswith("P196.")} <= available,
                "Forward or missing target dependency: " + module)
        if index < 5:
            require(module in PREFIX_MODULES and core_pin(row["source"]) == PREFIX_MODULES[module]["source"],
                    "Previously completed source differs")
            for field, suffix in [("source", ".lean"), ("object", ".olean")]:
                require(file_pin(root / ("work/" + module.replace(".", "/") + suffix)) == PREFIX_MODULES[module][field],
                        "Actual accepted prefix bytes differ")
        elif index < 7:
            require(module in SECOND_PREFIX_MODULES and core_pin(row["source"]) == SECOND_PREFIX_MODULES[module]["source"], "New accepted prefix2 source differs")
            for field, suffix in [("source", ".lean"), ("object", ".olean")]:
                require(file_pin(root / ("work/" + module.replace(".", "/") + suffix)) == SECOND_PREFIX_MODULES[module][field], "Actual accepted prefix2 bytes differ")
        else:
            require(not (root / ("work/" + module.replace(".", "/") + ".olean")).exists(), "New suffix object already exists")
        rows.append({"index": index, "module": module, "imports": row["literal_imports"],
                     "source_sha256": row["source"]["sha256"], "source_bytes": row["source"]["bytes"],
                     "source_git_blob": row["source"]["git_blob"],
                     "source_origin": row["selected_source_authority"], "canonical_source": row["source"],
                     "source_path": "work/" + module.replace(".", "/") + ".lean",
                     "audit_path": prefix + "ImportedAudit.lean.txt", "audit_sha256": row["audit"]["sha256"],
                     "audit_bytes": row["audit"]["bytes"], "audit_git_blob": row["audit"]["git_blob"],
                     "metadata_path": prefix + "ENDPOINTS.json", "metadata_pin": core_pin(row["endpoints_file"]),
                     "endpoints": meta["endpoints"], "type_examples": meta["type_examples"],
                     "audit_header": meta["audit_header"], "audit_query_order": "examples_then_queries",
                     "original_audit_layout": row["original_audit_layout"], "full_endpoint_count": count})
        endpoints.extend(meta["endpoints"])
        all_sources[module] = source
        available.add(module)
    require(len(rows) == 20 and len(endpoints) == len(set(endpoints)) == 22, "Full20/full22 target set differs")
    todo, closure = list(new_order), set()
    while todo:
        module = todo.pop()
        if module in closure:
            continue
        require(module in all_sources, "Missing project source in reviewed closure: " + module)
        closure.add(module)
        todo.extend(name for name in policy.imports(all_sources[module].decode()) if name.startswith("P196."))
    require(closure == set(new_order) | set(old_order) and len(closure) == 77, "Exact frozen closure differs")
    require(helper.NATIVE_PROCESSES == 0, "Data-only source validation launched native code")
    validation = {"schema": "p196-actual20-frozen-input-validation-v1", "status": "PASS_SOURCE_AND_DESCRIPTOR_DATA_ONLY",
                  "canonical_commit": CANONICAL, "plan": PLAN_PIN, "accepted_inventory": OLD_PIN,
                  "root_input_checks": CHECKS_PIN, "current_accepted_api_bindings": API_PIN,
                  "scope": SCOPE, "new_order": new_order, "old_order": old_order,
                  "full_endpoints": endpoints, "source_policy_checked_new_modules": 20,
                  "full_audits_exact": 20, "old_source_bodies_checked": 57,
                  "selected_trace_policy": trace_policy, "native_processes": 0,
                  "old_binary_body_validation": "Performed separately by actual_copy_receipt; descriptors alone do not validate objects"}
    original_rows = rows
    rows = [dict(row, original_index=row["index"], index=index) for index, row in enumerate(original_rows[7:])]
    require(len(rows) == 13 and sum(row["full_endpoint_count"] for row in rows) == 14,
            "Exact remaining13/full14 targets required")
    validation["original_full20_new_order"] = new_order
    validation["original_full22_endpoints"] = endpoints
    validation["new_order"] = new_order[7:]
    validation["old_order"] = old_order + new_order[:7]
    validation["full_endpoints"] = [name for row in rows for name in row["endpoints"]]
    validation["accepted_local_prefix5"] = PREFIX_PIN
    validation["root_prefix_admission"] = ROOT_PREFIX_ADMISSION_PIN
    validation["original_source_context_checked"] = 20
    validation["source_policy_checked_new_modules"] = 13
    validation["old_source_bodies_checked"] = 64
    validation["accepted_hosted_prefix2"] = SECOND_PREFIX_PIN
    validation["root_prefix2_admission"] = ROOT_PREFIX2_ADMISSION_PIN
    validation["original_suffix15_context"] = ORIGINAL_SUFFIX15_CONTROL_PIN
    return rows, selected, validation


def expected_copy_receipt(context, selected):
    return {"schema": "p196-actual20-old64-copy-receipt-v1", "status": "ACTUAL_SELECTED_BYTES_MATCH_ROOT_ACCEPTED_INPUTS",
            "authority_commit": CANONICAL, "root_accepted_inventory": OLD_PIN,
            "modules": context["ACCEPTED_OLD57_INPUTS.json"]["old_order"] + list(ALL_PREFIX_MODULES), "files": ordered_files(selected),
            "accepted_prefix5": PREFIX_PIN, "root_prefix_admission": ROOT_PREFIX_ADMISSION_PIN,
            "accepted_prefix2": SECOND_PREFIX_PIN, "root_prefix2_admission": ROOT_PREFIX2_ADMISSION_PIN,
            "selected_files": 133, "selected_traces": 5,
            "trace_policy": context["ACCEPTED_OLD57_INPUTS.json"]["trace_policy"],
            "old_compilations": 0, "old_replays": 0, "old_audits": 0,
            "new_admission_by_copy_adapter": False}


def actual_copy_receipt(root, context, selected):
    # The production path hashes actual source/object/selected-trace bytes. There
    # is no fixture flag, descriptor fallback, remote acquisition, or native call.
    observed = {name: file_pin(Path(root) / name) for name in selected}
    require(observed == selected, "Actual old copied bytes differ from Root's accepted selection")
    return expected_copy_receipt(context, observed)


def prepare_model(root, manifest, manifest_raw, context, rows, selected, validation):
    """Pure expected layout/model. This does not claim binary bodies were read."""
    root = Path(root)
    require(manifest["schema"] == "p196-actual20-strict-payload-v1" and manifest["scope"] == SCOPE
            and manifest["canonical_commit"] == CANONICAL, "Manifest authority differs")
    require(set(manifest["files"]) == required_payload_files(context), "Exact controller payload shape differs")
    files = {name: core_pin(expected) for name, expected in manifest["files"].items()}
    require({name: files[name] for name in selected} == selected, "Manifest old material selection differs")
    generated = {
        "evidence/FROZEN_INPUT_VALIDATION.json": dumps(validation),
        "evidence/OLD64_COPY_RECEIPT.json": dumps(expected_copy_receipt(context, selected)),
        "payload_manifest.json": manifest_raw,
    }
    for name, raw in generated.items():
        require(name not in files, "Generated receipt collides with frozen payload")
        files[name] = pin(raw)
    for row in rows:
        name = row["source_path"]
        require(name not in files, "New target collides with copied old source")
        files[name] = {"bytes": row["source_bytes"], "sha256": row["source_sha256"], "git_blob": row["source_git_blob"]}
    old = context["ACCEPTED_OLD57_INPUTS.json"]
    dependencies = {}
    for module in old["old_order"]:
        record = old["modules"][module]
        data = {"source_sha256": record["source"]["sha256"], "object_sha256": record["object"]["sha256"],
                "source": core_pin(record["source"]), "object": core_pin(record["object"]),
                "original_record_in": "provenance/ACCEPTED_OLD57_INPUTS.json", "original_record_key": module}
        if record["selected_trace"] is not None:
            data["trace_sha256"] = record["selected_trace"]["sha256"]
            data["selected_trace"] = core_pin(record["selected_trace"])
        dependencies[module] = data
    for module, record in ALL_PREFIX_MODULES.items():
        require(module not in dependencies, "Accepted prefix dependency collision")
        dependencies[module] = {"source_sha256": record["source"]["sha256"],
            "object_sha256": record["object"]["sha256"], "source": record["source"], "object": record["object"],
            "original_record_in": "provenance/ACCEPTED_LOCAL_PREFIX5.json" if module in PREFIX_MODULES else "provenance/ACCEPTED_HOSTED_PREFIX2.json", "original_record_key": module,
            "root_admission": ROOT_PREFIX_ADMISSION_PIN if module in PREFIX_MODULES else ROOT_PREFIX2_ADMISSION_PIN, "original_result": record["original_result"]}
    require(len(dependencies) == 64, "Exact copied old64 required")
    runtime = context["RUNTIME_AUTHORITY.json"]
    control = {"schema": "p196-actual20-local-suffix13-full14-control-v1", "branch": BRANCH,
               "canonical_commit": CANONICAL, "canonical_directory": CANONICAL_DIRECTORY,
               "execution_environment": "ROOT_OWNED_LOCAL", "scope": SCOPE, "source_plan": PLAN_PIN, "accepted_inputs": OLD_PIN,
               "accepted_local_prefix5": PREFIX_PIN, "root_prefix_admission": ROOT_PREFIX_ADMISSION_PIN,
               "accepted_hosted_prefix2": SECOND_PREFIX_PIN, "root_prefix2_admission": ROOT_PREFIX2_ADMISSION_PIN,
               "original_suffix15_control": ORIGINAL_SUFFIX15_CONTROL_PIN, "root_input_checks": CHECKS_PIN, "current_accepted_api_bindings": API_PIN,
               "payload_manifest": pin(manifest_raw), "files": ordered_files(files),
               "modules": rows, "new_order": [row["module"] for row in rows],
               "old_order": old["old_order"] + list(ALL_PREFIX_MODULES), "dependencies": dependencies,
               "dependency_compilations": 0, "dependency_replays": 0, "dependency_audits": 0,
               "runtime": runtime["runtime"], "toolchain": runtime["toolchain"],
               "checker_commit": runtime["checker_commit"],
               "limits": {"memory_bytes": 8 * 1024**3, "cpu_seconds": 1200, "wall_seconds": 1200, "jobs": 1},
               "original_intake": {"preferred": "ROOT_PRESERVED_LOCAL_ARCHIVE", "provider_acquisitions_by_controller": 0,
                                   "console_binary_export": False, "root_exclusive_acquisition": True},
               "scope_note": "Compile/replay/full-audit only remaining13/full14. Copy old57 plus separately Root-admitted first5 and first2: old64/133 files, native0. Preserve full20/full22 and hosted15/full17 context. Explicit local activation; no fabricated provider identity or whole196 claim."}
    return control, generated
