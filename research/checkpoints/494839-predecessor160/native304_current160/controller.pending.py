#!/usr/bin/env python3
"""Prepare exact304 persistent-column verification; Native195 custody binding is required."""
from __future__ import annotations
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "ci/494839-persistent-column-304-source-verification"
WORKFLOW = ".github/workflows/p196_persistent_column_304_source_verification.yml"
GATE = "research/checkpoints/494839-persistent-column-304-source-verification"
SUBJECTS = (
    ("P196.W20ScalarT240.PrefixTreeUnion", "0f25b865367e8b2d4ddc31a7e3e6f70ccfcad3fe"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree22", "44fca5c2e16c911b22f68278c06be74d5db471f8"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree23", "824d17f0a9a44c6cb0984ef2092e61a054615c64"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree24", "3202bdfe02458d7f8e8ac739813d535d9436bf1d"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree25", "33964409cd50ee2cd8cbe031567d2a9bb8f26bc2"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree26", "73b35efb631391ba4e1d96bd9d275fd9b19ece01"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree27", "2d54bde408dc2a3d501a9aa27855e8f3226cf7a5"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree28", "a7ef2db4384a11c1a2e0c6517ad208b48f9afd1b"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree29", "1391ee96f0827a87c374aa345486b2670b39ba2b"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree30", "60b6c2c3bfc409e9613a54add2a211e401fcd2e8"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree31", "6e3a70e9c2d456bc876d21da4636764f67beaa9d"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree32", "eb41ce9b3776ae4875f6acebba471803a6dde963"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree33", "36931d9456ceedcd546ec4a885646df8db8369b3"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree34", "8a346c004d16704f016ce5f14ae3a86b9afa4fff"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree35", "4beb5727e2bfe59e0f2bd4ed051951eae1120929"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree36", "6e99122e075fd028cd24e98ce09eaabb4df06810"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree37", "e930a0d5b61bbd59e5eee853616bd304bffb6e9c"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree38", "8893040409728aad50716646c1a26b713dae0fa0"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree39", "1f03ea502fa2a041a5c81c08e2fa513d715b87b3"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree40", "68ddccfbf5250a7f30797c48444f52f4461ab7f9"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree41", "0afdd2653107a03e9854805950190ceca5179c14"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree42", "01f1a92e886f98260aafe90a3860fb4bfa76095f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree43", "502f698c48415a4d525f30279e2fe69047c8508f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree44", "b3b1e57adacfc4df43258859da4d017d377dcfbe"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutTree45", "342bc6e85bacbb126aa52d371adee577305f3d58"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts22_00", "ed39877c4869b58048d350b66f434fb31e1043fe"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep22", "83ac05bfee41f6527100f37c0c0a913b81032e28"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts23_00", "52eb882625ee76899596f97305a2d221dcda03c2"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep23", "dafafefd846ed10971903540695c8614461e7924"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts24_00", "d5eff9b0324b6c8b870377b109856c70328e24b9"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep24", "7805b7eeba1b5250bed58eba9268ff849c6b31d7"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts25_00", "2cc8ed2bd73d2ecabc5f201d6f9dbd45beec84af"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep25", "dd24c049377fb76364986bf0761547a5dd0846f6"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts26_00", "05a7cdcb0fd9b6bcb759c57374d8b3360918d33f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep26", "4397d7a6199ebb66b4c9d9faebd739267b94ecfd"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts27_00", "0cc293d0063a1bc6de0c0e17827857047163b238"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep27", "d84bde13bcde65b4981d268b40e23971d6bc0bb8"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts28_00", "fbe30ce55384e50db4133d3b9773331787833d5b"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep28", "965ee5423375bde2178cead63598b7a96828283f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts29_00", "c5fb75acc499c94db6114179ee8cbebdcf44b716"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep29", "8f367b76a84661c35464ec6d869de070bec51d47"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts30_00", "f194092af69325974d451ba8541026282710ceb6"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts30_01", "eb18f4ddbab39a60495a5b6a7f5758bdf1d454ad"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep30", "fb3f0ffdd8056de1aab4ba18edd40b50073797aa"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts31_00", "458f6d992195320046f619c8a0dcb5a632800da5"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep31", "5a474d38a3740ccb7c3bc15999199e7944b88393"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts32_00", "ffa8a79a468052ce8487abeec44d143ea231b987"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts32_01", "ef13ba5bfd2190163a1e4ffe8758da84c7158e0a"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep32", "0c0d64a3831d7cf6b66d5dd8e5bacdebf8cd20fd"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts33_00", "5c46754105953ec10bf9411cdecb09f4ebcba0cc"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts33_01", "f8c1eb9f083f945da17cb0de4e9a7c7968d0d982"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep33", "bdb3b3f694484d27a53eec190646ff1e6f0e7f35"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts34_00", "e4c1cebada5552e1353ab388b2164f17c8849fed"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts34_01", "351bce305729187cbae1e3ba014ec08f9d1cde2e"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts34_02", "7dd8feba956e47db77520bbcefd3ce63a1e05ca6"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep34", "236364f9a3b6b744e66284739d9abc327cb584fc"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts35_00", "bac41289e4b5cc555cce2fc94dbc7a9cb46fedf0"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts35_01", "524ccf8a1ceced63d2b772a8da72e3469ed596ff"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep35", "4ac4350f936ae1345560c0136deeabb0af527e78"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts36_00", "f2a23419ce19bf8fe113a2d25e0294d2780915fc"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts36_01", "df1c1a98d5c4b130428e8c873f97701cba735537"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts36_02", "0d7a1c81ee130ada78577e3ce8d7b55f0e4c273e"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep36", "a667d61ae4f11492d445f517f4df9ccbd4d5bd5c"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts37_00", "15eda912c52e6adf46c8c27f25db2ce11da5be7a"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts37_01", "54570a23091ddc2f33b29ff763ff740c820a73d2"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts37_02", "fd425602c093aa4454f26ba7e0a97e11c08348a0"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep37", "797ab2ad155387d2b1af3a75eeaa815ea5b206fb"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts38_00", "f57aecbd56e03952eccb5141e2ba58387eacd002"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts38_01", "166a6b4599d1667ceb95e3bb766a746ae5bf96fd"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts38_02", "45af3332d492be3249e576050716a356396cbbc3"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts38_03", "06e627c14bb64fea7b1221fd6b1a414d838c1feb"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep38", "b0acdde586a92b04c59b293c330d3b75300586b8"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts39_00", "39ce4373fa3a87082dcfef72717ceccb9680466e"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts39_01", "7000840438a0e9cb2b63c03a99dae87a855127ae"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts39_02", "9715dc7aa4a136052a02d588fa54b730bd83a619"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts39_03", "8d5484011c8b9b1027ba1e3d07b2b1eca2343a05"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep39", "7aa360ba9e056567d5fab510cc942f4e86313bb5"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts40_00", "7003d846ef84b0220a8c4825aafb51b67e282cb5"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts40_01", "ecc681e78cf71380300714954978121aed80f412"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts40_02", "7bd246000f5dffe4f489a5c1393346f86d4c889f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts40_03", "9286c4fd074c638bab59edf4903d458da6fb783a"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts40_04", "da568095e96ca76e0535b1500c11df5c99ce2d1f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts40_05", "0607877e1486bedcb12636aea6a3090e7e1dee1e"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep40", "fcb871f3c3a456ee44a93eed633d6a8e494ffc4a"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts41_00", "b28ac82e41fce630ec885764412aa6a3788bb5fb"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts41_01", "54fdda5ed09ee3ffabb21400e480ecf06395fd57"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts41_02", "2b27d881063ce023d17902b02ce8b9dbef656d6a"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts41_03", "9d244dbd8ee149a7d48156f809fd9d52719728ce"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts41_04", "6b469a2944088da03d3ca3ef7c8c534aa3e683e1"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep41", "a626b4b53a4d6efeb5a3eab00c7d3da7e920a00c"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_00", "58a1b02c5e823ca596f7677b846df932fdb61ae7"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_01", "95e4f02f63598a95051e9ce4603bf799e85bf67f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_02", "d3c8f35eae61a9bea4ef00e00f4dfa5a91d76685"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_03", "b342492b88e56b80288e8198d188eae869096009"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_04", "f449f6495b419900ecfa518c04fbad42c20dd56d"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_05", "7586475867ab8cd95f3240d69b7d919f6176abda"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_06", "d49a375254b7e8fdbf6d9301c37c6cedb57362ec"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_07", "08676e314b217b56a6001b9b14890c7909371e8d"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts42_08", "ab6236a61f755f88b5fd1ed6a0f785e36a5475a6"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep42", "743a6badff05c0092f8ffb9ecfebaf6b7549f857"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts43_00", "2c52abd9b283355a91d433c3b4678eea8583520d"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts43_01", "2c96c43be6cb2454349da8c55366729932a12755"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts43_02", "8ffc4029f8d15bdbc02db1b63fbe9762721e85ab"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts43_03", "01554d0638b999cc6524086cb4b40439ee4eca5f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts43_04", "8e71f4c3350f7eca059da66de0068699beb13bb5"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts43_05", "2099c9b278b790b443a53e7637e59ac0085517a6"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts43_06", "f574d8f32ba7bf2d4b900cfca1df5d451868a030"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep43", "10da605fe874f087b36732909ee0182180f3c39e"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_00", "3fa3bf4f7b9a5ac5034ac6d0e3734febce203baf"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_01", "e383d5b0a56baa80bf70cc61b2a41aca5cb82923"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_02", "2f04b035eead8d2e0aaa4780deeaf64f1dd6bda5"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_03", "11bdeebd02bc1a46c16f7a3902e0d0af1d1536dc"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_04", "2268d34b073d972b3436bbd725d363b4ec90ebb3"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_05", "4f08907b07f871fcfe2f281f3e626d2600bb3da9"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_06", "88543c53a088bde3b3cc9d6db6c6c65bfe7742d4"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_07", "2e35eb9fefb4e0da0592766074e702a610ba7bd0"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_08", "aa279a00ea1ec77913f3ab36a4f7a60fe7d79f79"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_09", "781ed8fc17bbe796573a6445e9d1b3f1e5fa314f"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_10", "7dd3523c427604aed84c1a1e48124d7815f6e5c4"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_11", "394f7deb41834d84b1632d0288705b3a5f1f98ae"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutParts44_12", "975c692a3402e83f0fb083744ce2126ae7503754"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep44", "52efe1f313f780bf23d1ebd526bc1a1057292550"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutSeeds", "e6e4e6c0acc8b5668b8586018e6c8f16e8c4a4e2"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCutFinite", "6fe11934b5fe8f8b775c123f6e1f9107c4bd65c2"),
    ("P196.W20ScalarT240.Terminal22TenZeroThirteenEightWidth", "9f772c97e5fa978badedba462ed7d3588b3cffca"),
    ("P196.W20ScalarT240.Terminal22PersistentColumnFiveCut", "2f6f24aeaedd4dedfc2c45121ffb6fd1409c2cae"),
    ("P196.W20ScalarT240.PrefixTreeForest", "2ec31051e51a7ab287a3d417fe5e7216b0aa1b38"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnTrees", "c1bbd86b5fe7310abbaa625b1eb9ba6911477765"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts22", "86d0065697beaa28e60768a80a053e01bdce45e6"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts23", "087294eda9cbf1a176270fb17d387f2125d794d7"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts24", "3f27d6c6469c2a06f451c0a15d4093d76a68cc96"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts25", "e9056c5e735fd998943e2d2efab3c089bc802eb4"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts26", "d24b1f6d874e35f56f4b315ed6dd24f66b5c5b0e"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts27", "4f700ecf964c2d9863f1a57775c7f2b2668686a3"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts28", "3ca34db6933355dbcaf4fc89b4003e939f3380db"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts29", "75d820d557f33042b82a8c9e2c2e6b9bafbeea78"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts30", "ebe04ac9f99a95f1448cffdc79fbf2d9ff552cdb"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts31", "adfdc0ab8d0b024c5575afe9acdb54ecc96b9aba"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts32", "9af61aa02e641ee3bc172c7987434d01fd52468c"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts33", "cf85e1fadbf1d775388353478cc1fa0c6b562da2"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts34", "a4006a8239bd18192c5b800a676cccf193afc4db"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts35", "59bd4912243cd35262321a13e3ca8a65fc361515"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts36", "63b6ba6049c4ffe4a4f50e4e8a283ab97a03d03c"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts37", "0cef712ea774013414fa2b521b5bba9c761d7f53"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts38", "8022d4bc777f50165d98bb286fe30fadeb2b609a"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts39", "91348c1ee83129ccfb2f39c2fd88d0fbca5f0deb"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts40", "56d6d49b82ff8575cd4c81163d1ac339b57eab85"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts41", "fef5a7940f491425b401c62fdfb4d3fa5bdf1c08"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts42", "e92f851cf4b17c113908b8631e4ca9022e016420"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts43", "dfcac5cf6b5a2f7b82fa05f47003958449c89f25"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts44", "44cece20e5960ed48f8c31cb2d221956ddcd2b3a"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnSeeds", "559c9fd0f487ca476acdc7a26d457d2b976397fb"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnFinite", "f525f4eec6d868425a9d7d823c1c367a1e68812f"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenIncoming", "49d92934c8fdb7536d7886a618bba0343c46ebb5"),
    ("P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumn", "c60d352ad47d9f6d7b624e2a6573d489c58c5711"),
    ("P196.W20ScalarT240.PrefixTreeMixedDepth", "937e4f64438b43df26b89e1bcaf6392b55b4ed18"),
    ("P196.W20ScalarT240.PersistentColumnActualGuards", "f1b8c1055afa717d402d3159cc45bdf3f5d90ad9"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutGuards", "35e02d8233db46cec1959b2a46eae244de85827e"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree22", "cbc710ed2d2692a3635d47f29e503da8ab2e076b"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree23", "e85f65383d42aca91d39160e9a4e6e22f14fc835"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree24", "128f31f888a521ad3e30cd148810da8929d9b64f"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree25", "74e21cfb75c25bb2915a836b72d9338b35c202d1"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree26", "7386ec7f0197da4771ea9fc0c2d95884534291bd"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree27", "c807d8de59bba19a9ff4386283376cf0f2f09be3"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree28", "ccdb0881c7ef49b30ace3ca0faf2866a2ba1281c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree29", "efcf42e80871a33d3e96bc2dbfc6aef83503a5c1"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree30", "b29dffbdf559932eae0d644d1b9a941d1054db64"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree31", "0841c0be2417da9bc693e7ae88cd134a9da6dada"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree32", "6670de5de4dd13ad0e34c9c95cebd46ff995b3c6"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree33", "e9757823e109fa63678df750f5918fae5298ccdc"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree34", "32fa44ca93dcec5410b3f37feafa7a4d611ed61c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree35", "56b97181bc1d8a8f49e8f724095ebc00042ca56e"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree36", "d2df99ad25f3f1090ea147dab24e989f3e8652ef"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree37", "b88e70e9fc16e13bda4c6117718a13993d5287ad"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree38", "a6ff91cfd8f879e5509e683e27e956e5a11d86d6"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree39", "9462b1a132dc396162618947980b909e2d81fee0"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree40", "7597c372206364ef7f80d08b93770db412ee82d6"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree41", "ea90f1e3ad1a131059975aa41f1bdaca0c1bd70f"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree42", "5cdd88b65f350475f915d46b6ac859f1a0d752a9"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree43", "4311bf8da46e8d72f9f8b423eb906ff698ed9b8b"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree44", "8b3af54cf3f7a78b5b4c368b3dddcb708ab0263a"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree45", "da782f41b6a70ff34cdd95b6ef3216955a0090bf"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree46", "65fe17f84cff413ee728245402d356441e8cf654"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree47", "8a1fcba5d8cc28950a4b5394b09a7e46f654e4b5"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree48", "404902d50cf8bd1e28a9155280c8048704fcf83c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree49", "e108ae82c84f6ab8a2f6aba286d89f5ef7c7552d"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree50", "9f12cda34925ed9ee1569cea052bffdf9e75f47d"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree51", "23aac659aa238b74eb51821ba3d6c8782b95b6dd"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree52", "db8c3fe8d3d8ae112253670986e04406856b40c1"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTree53", "3b2f702795f6e9695b3769822b6956848b7bbbb3"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup22_000", "06de0d17d71023f14ca93a28e91ff6d34eb9cf96"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup22_000", "ed76023f6d56d8fa087b59721ed2cd5d4fc9956c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup23_000", "89dcb8951bfa6a719673b4ec35cfc3b1b58119a2"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup23_000", "64454aae0867e6144a8ad451267e13beb0a9a72b"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup24_000", "d39943b9cf462c5db3c7da03522bc955b9aa4b15"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup24_000", "49e71dc6dd96f0c27df404e75ce05738c15ed56b"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup25_000", "9616268acad62a80b93021e2b65a97079070f756"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup25_000", "33fae1a3ed46dbb61630ac97865b962d2514d554"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup26_000", "814cbd3f5c3b6a325bf2fce50b657f7401a2c0b2"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup26_000", "57bfb01dbc65d59e91a2491113540bae9097cf53"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup27_000", "31d5015fb9e88ac95889b72c5caba34be3aa2937"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup27_000", "eaa10fa7e0b326fa5f8186269a2f3758277d3990"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup28_000", "a54e64bf43bb2a65e0848fb92e054f4f9c9603a7"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup28_000", "93bceddd912770e575ceeec03b15314180949595"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup29_000", "9ac2ab7cbea10b0ef88bfb7cdbeca0bb96b4d47d"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup29_000", "f205e0bd139aee21bcaf75193bd2226e1182db70"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup30_000", "f551855149701e1340eafb0dd840fb84b46d90ad"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup30_001", "0393eb8f882b6089a5009f450be6c802478daac2"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup30_000", "4712c9c70b189f683b3efa1c0f3cf31c343a14d6"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup31_000", "e921f9facdc6ec659cee929f0f7f6563d8ee1534"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup31_000", "252174de96a6770145d76d2a27569a56bc1c029d"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup32_000", "88b1ed6eed50c7ee07bce47b4a1e975d1a450490"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup32_001", "ce67bafe05e24be03e776a5b29827b601c90c0b9"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup32_000", "0066fe0c417985a4a6bedf95a6556de692e7741b"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup33_000", "874d3a729ed28a8e6401de0fef1a507ca01163c2"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup33_001", "8f62ba41fdc5befd4223be2439d7d5e91fc9c768"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup33_000", "5200b0e9b1ff533f96496fd2b6f87a5b4ced7e08"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup34_000", "7431394cfc4909a7c056a8b006ec5e8ef184378d"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup34_001", "cbb5123013cf6eeddb643d46c1b1148c3250b56f"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup34_002", "2fdc2dc7ea2d787904e06b20366e96ccb2406645"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup34_000", "258ad9c0987ff6039c1e558c3c6b832124f23ed4"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup35_000", "52ab01d80f25c5501f38de14780655b9665ded34"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup35_001", "e1eb369539e05b3fc2846811f0cc27dc902d9540"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup35_002", "df04c440de99db1184e2c98b3997703cf5f704f1"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutTwoGroup35_000", "51d363ac4b51bec116fab4dc1c43eb0fe6a69787"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup36_000", "7332166c42843b0e2ad20119c57efcee929fbe94"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup36_001", "5e19abdf64b3830c0682bf226fd18a6a1b2cd5e9"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup37_000", "479dc688aece22cbd7b680bd0956bb0147e0f572"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup37_001", "a9f19952ff7356c891a330e0724c6106b8d7119a"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup38_000", "e756964811b813c202923d0cdbd11d39d648ed09"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup38_001", "cf215bfb429d7439e8461da76448ce2fdd9b769f"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup38_002", "1d827b8898a10f7280433c918954d49632ac9ba5"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup39_000", "5c00bfe6b93bdceb000bb242bf3b084aeb3ef885"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup39_001", "c231a36d2d64704abe76e21a7666234fe9b11ceb"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup39_002", "a7518f0b6f275269fbadde21ccea6212358a5216"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup40_000", "2e796ecc0d0d0ff9dcc32f5ee5a375b658889dd6"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup40_001", "37fb8a96366a462d86420313d2bdc0b6c5b94611"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup40_002", "7b2c3eebe1be4e716f222eeae39ca070671e6e77"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup40_003", "38dbf2512ee01918c7845a17f0c674aed90994a5"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup40_004", "e6e367ad697cc365e1b8fbb40e0021a34d493c54"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup41_000", "1c046e84d4d22a52376d26b9e62360e36321d8bb"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup41_001", "e67138b2746fbd99df523acfed3c9776e880855a"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup41_002", "aac481407e243c441b9bdb9a709fac14d7d696e7"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup42_000", "47ec19aa1bbd4acc8f0af782950ee20ac0ee8403"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup42_001", "b3f3dab2b8d3db482cc13c1e54b2087d9fa85086"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup42_002", "000d3444df573a7b87a0730c896cad6fa189caa0"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup42_003", "ba1be68550a0d2fe6569dc9a7380a3200adae278"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup42_004", "72c24db4e6804adad304b4c17c17f4c952e9dcb5"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup42_005", "3b24a0afd1459fb7bc508463ca395043dd8e255d"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup43_000", "b864f94beeaa9a34f7af9961eb8f99c6ec4444ef"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup43_001", "46eb9c80c863421d8416727aa3ce2b591e93e855"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup43_002", "1a8b77b145386ea7eac9b9a917ad16c1d2763ee5"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup43_003", "002e6f4ab73778e0aacf90d6fa09bde4d903d7e2"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup44_000", "3f4bf36c3fd4ebb52d3d9e220bd5ef759c470d42"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup44_001", "210364d45f067e28efd95501805fd483823c1151"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup44_002", "09c838f6a53e8c45c7970e4b0486239981f3192b"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup44_003", "27f47086dbb532281804320844f3c8133ed5f338"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup44_004", "8c0130e54e40f1d97588771e56897b2dd6341c7b"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup44_005", "0af243d1c8aeb1c26799fd6e11342e1ec188f422"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup44_006", "3e3cf972b1b4618e44a697801ebf73d903281fea"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup44_007", "267196798e3116f614fd6b87aae4d7778f5756ae"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup45_000", "0b42657f0f1a373e6a965417326cf429f6b5c9f4"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup46_000", "b11331456fe536a45ae23924c9b62ae8874774a4"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup47_000", "b5e9e2a8002f72622947a87ab0bf99207fb086b6"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup48_000", "03ee39e12d3a8e11cdcf608f2421f43e4181f1e8"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup49_000", "7814aeaf20b2d9e8608b070427fa400ee483bbec"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup50_000", "ba628f4153bf2e7da24522937e493a65cf6a3434"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup51_000", "de8c9c5029d0a9122edee6c4ae4e12454027e0c3"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutOneGroup52_000", "4023e6f0532dc9fa1f7f14d2d2703d61c6dcd8a4"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep22", "d5b76407bcafb5b1fd897eef13ba99325950e018"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep23", "44ffbd052080c78f18853d6203f3d7549c20f33c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep24", "8c78ebe2f7921df243047e95341ecd34bbe43e6c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep25", "f384bc39d2a32f477c6d80d65e59303bd551dd23"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep26", "a0b275677e47f9172ed3b7dfef7bae7bfda4f0ba"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep27", "38eb70b3c2b6c8a264b5bc6ab403b03ae4ebceeb"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep28", "01c26b6872f42b700f38c8e62bbc5452bdaea565"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep29", "8686aec48166654540da84ed2651a9c1e0961e96"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep30", "e72a5f5b3089a0fca3dd53fbba3d56bb1b0f8d5e"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep31", "260e8dc7a9e292f68c0851f1f68b6720b3978f3f"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep32", "f3a02059b5bb5cad2afdc4b7bfccaf779d2c87a3"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep33", "d4e937773e7eef90c14958a06a77f7211385a75c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep34", "a2257196746cd18c1c728369443b116a7a7fe73c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep35", "0e9cfed1aadc050d47af188e840abcd1c9b173fe"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep36", "7c686f56931cba4f8e3c272ac5e7d41b4dc7ec49"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep37", "05fca7050f89559ff209bc3b591b61c5c0b55e74"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep38", "a2001f7633e14aafcb9ba35a40d46cd96eb5b8ff"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep39", "1c262e1b440ba5ac9e5c3053ba068aa7596cdbe4"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep40", "ffdfb5ccb57a907687d7bb35f65ab5afe712ad45"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep41", "83b715adb83562823ae4f0e2ef0201df2903238c"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep42", "50a02049598e5ff1a3ccccb08816aac7321c1b01"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep43", "4a4f8be7d4e2647f1f8bb601f2545416f2353c1b"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep44", "e4f358707b711b6e135beecf9d2804f1d22bb684"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep45", "f87309488ec501ed3f8ed4f3ddd6b6d2804d3897"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep46", "95bb741680edd2878338319836ae29522d1e3494"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep47", "0e4184841dc7aeb73100a8f70c65afd5d7683d07"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep48", "353b5d1583e3301ca8fcb465887429d566c3efb3"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep49", "3b78131793d61f34b8a6a6c6e85f88b86bb10368"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep50", "c7b57ea577a7fa8adb1444d8a614103b63c79521"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep51", "b8bd9ba6a5191942935999d49720856763511660"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep52", "cc1d2647022118380d7f38bb34af07df2c334a73"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutSeeds", "9919e5de759856b8d6991b2accbacb7e67f7f675"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutFinite", "961571bb6e7a7b34270f4d560b7c2fa504688d4a"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourTransport", "679f9089244a4c8fa6335bf38fc57175fb47b8d0"),
    ("P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCut", "56c3847574cbd6723b3ba86d6ccde23cf29d7d57"),
)
PREVIOUS_SOURCE_PINS = dict(SUBJECTS)
OFFICIAL_AUTHENTICATION_BASIS = {
    "git_blob": "94bde0aed28def17d7f73a6892972297475c6bfc",
    "bytes": 367622,
    "sha256": "f0fa1798c2473d63a63b1e59805ab8f3708ca1563fb77303456c0cf1b86f5d5e"
}
SELECTED_OFFICIAL_MODULES = (
    "P196.W20ScalarT240.Terminal45TenNineCut",
    "P196.W20ScalarT240.Terminal45TwelveFourteenCut",
)

STD2_MODULE = "P196.W20ScalarT240.ClockZeroThreeRowCellFinite"
STD2_METADATA_PINS = {
    "STD2_CONSUMER_API.json": {
        "git_blob": "6e07c9111458df7e2e640ced473d23489bd87dfb",
        "bytes": 14048,
        "sha256": "84531ace55841f911e95d7d687b24ca55fb5b6456848f3ab6b2b35cc30ddf6c2"
    },
    "STD2_RESULT.json": {
        "git_blob": "3b7211a83d952ee989bf54767f20ad0e25a228f1",
        "bytes": 14287,
        "sha256": "bcf77e433e493228a7dbf41f922fa272aec4b814bccdb9efb53c6c1672411d98"
    },
    "STD2_AUTHENTICATION.json": {
        "git_blob": "efbb1922abbc21a18745e7427c032f876a86b08c",
        "bytes": 12671,
        "sha256": "37754191b73ff99d552165df3432d636be84dfb5d9c698d491a7c43100d0338a"
    },
    "STD2_RETENTION.json": {
        "git_blob": "354aea01923a28d0c5922749dfac7d2990e3d46b",
        "bytes": 24813,
        "sha256": "5847595d399294b1bfbc5ae3825b81f8f5147ece4e37fa499ff7c7a577c39490"
    },
    "STD2_ROOT_REVIEW.json": {
        "git_blob": "692a7a656497b118e3d682421a81258d76dac00d",
        "bytes": 13112,
        "sha256": "dd6c6563a558a70e6467055fd962e19d9ade3e52a5380301fa8be88adb451e79"
    },
    "STD2_PUBLICATION.json": {
        "git_blob": "5cc99f5b4cab4d4410e3911ba9c519b3be183db4",
        "bytes": 4034,
        "sha256": "ad859a9ca26649d984101c4d5f086cad7010dd019d88f5d949115685092b0574"
    }
}

REUSED_OFFICIAL_OBJECTS = {
    "P196.W20ScalarT240.Terminal20TwelveFiveOneForced": {
        "source": {
            "bytes": 1702,
            "git_blob": "93454b3b92f56a73be730dc57e87d9392936501d",
            "sha256": "4fb245171aa944ff08a16b234135358698b634495ed2d6b4e8bea9876bd102c9"
        },
        "object": {
            "bytes": 43360,
            "git_blob": "f94d0dc320dad37664b7502f6918ff83559b6ba8",
            "sha256": "d6919354c085611f77383482f480dc7dfbf3ea25327b321287189e07e3f7d7f0"
        },
        "elapsed_seconds": 0.9059202500000083,
        "axiom_commands": [
            "caps_phase20_low_twelve_five_one_forced"
        ]
    },
    "P196.W20ScalarT240.Terminal45TenNineCut": {
        "source": {
            "bytes": 3787,
            "git_blob": "e7a0aa951212d960b6af9438dc33ce7b6af998a3",
            "sha256": "a242aa3b4123ba953a72280f30b485ae6b3c1cf945277f720e633e0e567a73ac"
        },
        "object": {
            "bytes": 89552,
            "git_blob": "5d9fdee7b465e29ec2ec80bf36c107c3d5a0dccf",
            "sha256": "44b2b4eb4bbb28195ed8f97c0bfcb6f6faf0cfca7c4445888a34e2b3b644d6f6"
        },
        "elapsed_seconds": 0.6055005900000197,
        "axiom_commands": [
            "step45",
            "step46",
            "step47",
            "caps_phase45_ten_nine_impossible"
        ]
    }
}
PRIOR_OFFICIAL_RESULT = {
    "git_blob": "c1da7ab9b9200792967bbfed11c1c9ab3f9ad9fa",
    "bytes": 156512,
    "sha256": "852f9dd8ef0e905e99338e767e8d9f4a5c15a5fb3b5e9154ffae54c9a9a31f85"
}
PRIOR_OFFICIAL_AUTHENTICATION = {
    "git_blob": "a23243e4d0bb27d0c22995e726e0e0df91aae82d",
    "bytes": 6451,
    "sha256": "44f66f2157c6b429ed16f667ac883f0286a15a5c6d096d22dea20a03f64cfadc"
}
REUSED_OFFICIAL_TRANSPORTS = {
    "P196.W20ScalarT240.Terminal20TwelveFiveOneForced": {
        "kind": "raw",
        "pin": {
            "bytes": 43360,
            "git_blob": "f94d0dc320dad37664b7502f6918ff83559b6ba8",
            "sha256": "d6919354c085611f77383482f480dc7dfbf3ea25327b321287189e07e3f7d7f0"
        },
        "retained_commit": "a72ef951376adce3ac8b90fc1cb84d4c59e8b224",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/failure/51898050315/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal20TwelveFiveOneForced/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "ea5a83fe54a863e6f7836b1a09c448cc9105e665",
            "bytes": 27938,
            "sha256": "2d2f5acfe9a1a13dcb7c8120f2e8cb12e99cff20710f9a923e8c97b657d68851"
        },
        "authentication": {
            "git_blob": "a23243e4d0bb27d0c22995e726e0e0df91aae82d",
            "bytes": 6451,
            "sha256": "44f66f2157c6b429ed16f667ac883f0286a15a5c6d096d22dea20a03f64cfadc"
        }
    },
    "P196.W20ScalarT240.Terminal45TenNineCut": {
        "kind": "raw",
        "pin": {
            "bytes": 89552,
            "git_blob": "5d9fdee7b465e29ec2ec80bf36c107c3d5a0dccf",
            "sha256": "44b2b4eb4bbb28195ed8f97c0bfcb6f6faf0cfca7c4445888a34e2b3b644d6f6"
        },
        "retained_commit": "a72ef951376adce3ac8b90fc1cb84d4c59e8b224",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/failure/51898050315/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal45TenNineCut/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "ea5a83fe54a863e6f7836b1a09c448cc9105e665",
            "bytes": 27938,
            "sha256": "2d2f5acfe9a1a13dcb7c8120f2e8cb12e99cff20710f9a923e8c97b657d68851"
        },
        "authentication": {
            "git_blob": "a23243e4d0bb27d0c22995e726e0e0df91aae82d",
            "bytes": 6451,
            "sha256": "44f66f2157c6b429ed16f667ac883f0286a15a5c6d096d22dea20a03f64cfadc"
        }
    }
}

CURRENT_REUSED_OFFICIAL_OBJECTS = {
    "P196.W20ScalarT240.Terminal20TwelveWidthTwelve": {
        "source": {
            "bytes": 3657,
            "git_blob": "cd119746b8cfe1443c6c44d95421bfbf181d6e03",
            "sha256": "46d40a23f31893d9d0acc6d9322b83e0a502974b803e063837bf01d14bd9506d"
        },
        "object": {
            "bytes": 103200,
            "git_blob": "0b843abb0b1878f58752bac9f6c5f6402822a59a",
            "sha256": "1b2e6623b567c57dc3c8b4e48c442a0abf400df5883d3d20badffd95ddc996d7"
        },
        "elapsed_seconds": 1.3082920350000222,
        "axiom_commands": [
            "caps_phase20_tail_nine_not_width_eleven",
            "caps_phase20_low_twelve_five_width_twelve",
            "caps_phase20_low_twelve_width_twelve"
        ]
    },
    "P196.W20ScalarT240.Terminal45TwelveFourteenCut": {
        "source": {
            "bytes": 5241,
            "git_blob": "f9bcc1ebc3e3f8886c3ce4bf9790a95fdb972551",
            "sha256": "eec1159348aa37a6f4e6345d8d395237622e85dbd4009b298025c4b52c90bc04"
        },
        "object": {
            "bytes": 131104,
            "git_blob": "015cde5ec78165dbce78cf453793bc29daa3dd1c",
            "sha256": "1b901c7218d33db70d7bd30dd265ba55318133f892b124c1162bbac485f0b904"
        },
        "elapsed_seconds": 1.2086735139999973,
        "axiom_commands": [
            "step45",
            "step46",
            "step47",
            "step48",
            "caps_phase45_twelve_fourteen_at49",
            "caps_phase45_twelve_fourteen_third53_ne_six"
        ]
    }
}
CURRENT_REUSED_OFFICIAL_TRANSPORTS = {
    "P196.W20ScalarT240.Terminal20TwelveWidthTwelve": {
        "kind": "raw",
        "pin": {
            "bytes": 103200,
            "git_blob": "0b843abb0b1878f58752bac9f6c5f6402822a59a",
            "sha256": "1b2e6623b567c57dc3c8b4e48c442a0abf400df5883d3d20badffd95ddc996d7"
        },
        "retained_commit": "b3d327e42af68c6d64936a71d58790780e730047",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/failure/51901969723/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal20TwelveWidthTwelve/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "371f3af7a7a59b9b3d1cfe914a22ce603fa34746",
            "bytes": 10703,
            "sha256": "92a5371f114ccd56f1b04408bb7843f9f32547e23b5698b19d7d588ebb701c68"
        },
        "authentication": {
            "git_blob": "0f931f3426614bd38fc8f25c932d0a7453b54dee",
            "bytes": 16523,
            "sha256": "13f389532af4bb6fd43159a3c8e6f7619b424b4e844c088791ce988c6e3d1be4"
        }
    },
    "P196.W20ScalarT240.Terminal45TwelveFourteenCut": {
        "kind": "raw",
        "pin": {
            "bytes": 131104,
            "git_blob": "015cde5ec78165dbce78cf453793bc29daa3dd1c",
            "sha256": "1b901c7218d33db70d7bd30dd265ba55318133f892b124c1162bbac485f0b904"
        },
        "retained_commit": "b3d327e42af68c6d64936a71d58790780e730047",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/failure/51901969723/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal45TwelveFourteenCut/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "371f3af7a7a59b9b3d1cfe914a22ce603fa34746",
            "bytes": 10703,
            "sha256": "92a5371f114ccd56f1b04408bb7843f9f32547e23b5698b19d7d588ebb701c68"
        },
        "authentication": {
            "git_blob": "0f931f3426614bd38fc8f25c932d0a7453b54dee",
            "bytes": 16523,
            "sha256": "13f389532af4bb6fd43159a3c8e6f7619b424b4e844c088791ce988c6e3d1be4"
        }
    }
}
CURRENT_OFFICIAL_RESULT = {
    "git_blob": "6a0164b36a723fb7d39dadbf9b9dafd07b4525ce",
    "bytes": 160710,
    "sha256": "098e12d6e270903bd896b84971b17dd5faacb5f34d8c9a1b9afc5fc17f252758"
}
CURRENT_OFFICIAL_AUTHENTICATION = {
    "git_blob": "0f931f3426614bd38fc8f25c932d0a7453b54dee",
    "bytes": 16523,
    "sha256": "13f389532af4bb6fd43159a3c8e6f7619b424b4e844c088791ce988c6e3d1be4"
}
ALL_REUSED_OFFICIAL_OBJECTS = {**REUSED_OFFICIAL_OBJECTS, **CURRENT_REUSED_OFFICIAL_OBJECTS}
ALL_REUSED_OFFICIAL_TRANSPORTS = {**REUSED_OFFICIAL_TRANSPORTS, **CURRENT_REUSED_OFFICIAL_TRANSPORTS}

UNKNOWN_NATIVE103_SUBJECTS = [
    "P196.W20ScalarT240.Terminal22ThirteenPrefixScaffold",
    "P196.W20ScalarT240.Terminal21IncomingTwelfth"
]
SUBJECT_PRIOR_STATUS = {module: ("UNKNOWN" if module in UNKNOWN_NATIVE103_SUBJECTS else "NOT_INVOKED")
                        for module, _ in SUBJECTS}
RECENT_SELECTED_MODULES = [
    "P196.W20ScalarT240.CarryTaggedPrefixTransport",
    "P196.W20ScalarT240.ClockOneBoundaryCompatibility",
    "P196.W20ScalarT240.ClockZeroFiveRowCellCasesTree",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFiniteDefs",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart00",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart01",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart02",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart03",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart04",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart05",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart06",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart07",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart08",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart09",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart10",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart11",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart12",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart13",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart14",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart15",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart16",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart17",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart18",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart19",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart20",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart21",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart22",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart23",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart24",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart25",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart26",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart27",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart28",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart29",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart30",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart31",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart32",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart33",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart34",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart35",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart36",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart37",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart38",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart39",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart40",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart41",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart42",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart43",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart44",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart45",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart46",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart47",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart48",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart49",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart50",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart51",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart52",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart53",
    "P196.W20ScalarT240.ClockZeroFiveRowCellFinitePart54",
    "P196.W20ScalarT240.ClockZeroFiveRowSelectedCellFinite",
    "P196.W20ScalarT240.ClockZeroThreeRowBoundaryCompatibility",
    "P196.W20ScalarT240.MovingBoundaryCompatibility",
    "P196.W20ScalarT240.Terminal20TwelvePhase27Guard",
    "P196.W20ScalarT240.Terminal45GlobalDomain",
    "P196.W20ScalarT240.TwoStepCarryTaggedPrefixTransport"
]
RECENT_API_PIN = {
    "git_blob": "d0b1bf2fe4a6ca8afc0dbd0a224e773807f48ee3",
    "bytes": 284251,
    "sha256": "408524273f6c3a28322c20b28b2e370d99c928ad5b741a6c648fec3519ee0b09"
}

NATIVE195_RESTORATION_BASIS = {
    "git_blob": "e5b04abce6bab93c4e7291b336f759659f3e794c",
    "bytes": 1440703,
    "sha256": "f4c8d388e108a9fd4518e8539723f9ba089fbe3543b7deaa258f9734f7240e42"
}
NATIVE195_API_PIN = None
RECENT_INSTALL_MODULES = [
    "P196.W20ScalarT240.CarryTaggedPrefixTransport",
    "P196.W20ScalarT240.ClockOneBoundaryCompatibility",
    "P196.W20ScalarT240.ClockZeroThreeRowBoundaryCompatibility",
    "P196.W20ScalarT240.MovingBoundaryCompatibility",
    "P196.W20ScalarT240.Terminal20TwelvePhase27Guard",
    "P196.W20ScalarT240.Terminal45GlobalDomain",
    "P196.W20ScalarT240.TwoStepCarryTaggedPrefixTransport"
]
NATIVE195_SELECTED_MODULES = [
    "P196.W20ScalarT240.Terminal21IncomingTwelfth",
    "P196.W20ScalarT240.Terminal21IncomingTwoColumnActual",
    "P196.W20ScalarT240.Terminal21IncomingTwoColumnArithmetic",
    "P196.W20ScalarT240.Terminal22N12OneCoefficientRestrictionGuards",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnFinite",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnGuards",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts22_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts23_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts24_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts25_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts26_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts27_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts28_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts29_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts30_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts31_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts32_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts33_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts34_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts35_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts36_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts36_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts37_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts37_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts38_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts38_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts38_02",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts39_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts39_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts40_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts40_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts40_02",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts40_03",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts41_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts41_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts41_02",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts42_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts42_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts42_02",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts42_03",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts42_04",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts42_05",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts43_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts43_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts43_02",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts43_03",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts43_04",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_00",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_01",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_02",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_03",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_04",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_05",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_06",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_07",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnParts44_08",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnSeeds",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep22",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep23",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep24",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep25",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep26",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep27",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep28",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep29",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep30",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep31",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep32",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep33",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep34",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep35",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep36",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep37",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep38",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep39",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep40",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep41",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep42",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep43",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep44",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree22",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree23",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree24",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree25",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree26",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree27",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree28",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree29",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree30",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree31",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree32",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree33",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree34",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree35",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree36",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree37",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree38",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree39",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree40",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree41",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree42",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree43",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree44",
    "P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnTree45",
    "P196.W20ScalarT240.Terminal22TenOneTwoSevenCutGuards",
    "P196.W20ScalarT240.Terminal22ThirteenPrefixScaffold"
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_RE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
ACTIVE = set()
HTTP_CALLS = []
START = time.monotonic()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def pin_bytes(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
    }

def verify_bytes(data, expected, label):
    actual = pin_bytes(data)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(actual[key] == expected[key], label + ": " + key + " mismatch")
    return actual

def pin_file(path):
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    with path.open("rb") as stream:
        while block := stream.read(1024 * 1024):
            sha.update(block)
            git.update(block)
    return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def atomic_json(path, value):
    data = (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp-" + str(os.getpid()) + "-" + str(time.monotonic_ns()))
    with temporary.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)
    return pin_bytes(data)

def safe_name(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "invalid archive name")
    while name.startswith("./"):
        name = name[2:]
    require(name not in ("", "."), "empty or root archive file name")
    path = PurePosixPath(name)
    require(not path.is_absolute() and all(p not in ("", ".", "..") for p in path.parts),
            "unsafe archive path")
    require(str(path) == name.rstrip("/"), "noncanonical archive name")
    return str(path)

def module_file(module, suffix):
    require(MODULE_RE.fullmatch(module) is not None, "invalid module name")
    return Path(*module.split(".")).with_suffix(suffix)

def prepare_shared_import_root(original_library, new_library, shared_library, original_modules, subject_modules):
    original_library = original_library.resolve()
    new_library = new_library.resolve()
    shared_library = shared_library.resolve()
    require(original_library != new_library and shared_library not in (original_library, new_library),
            "distinct import and output directories")
    require(original_library.is_dir() and new_library.is_dir(), "import directory prerequisites")
    require(not shared_library.exists() and not shared_library.is_symlink(), "existing shared import root")
    original_modules = set(original_modules)
    subject_modules = set(subject_modules)
    require(not original_modules.intersection(subject_modules), "original and subject module overlap")
    originals = []
    subjects = []
    for module in sorted(original_modules):
        source = original_library / module_file(module, ".olean")
        require(source.is_file() and not source.is_symlink(), "original import file missing")
        require(source.stat().st_mode & 0o222 == 0, "original import must be read-only")
        originals.append((module, source.resolve(strict=True)))
    for module in sorted(subject_modules):
        source = new_library / module_file(module, ".olean")
        require(not source.exists() and not source.is_symlink(), "subject output already exists")
        subjects.append((module, source.resolve()))
    shared_library.mkdir()
    rows = []
    for kind, entries in (("retained-original", originals), ("new-subject-output", subjects)):
        for module, source in entries:
            destination = shared_library / module_file(module, ".olean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.symlink_to(source)
            require(destination.is_symlink() and destination.resolve() == source,
                    "shared import resolution")
            require(destination.is_file() == (kind == "retained-original"),
                    "original present and new output absent")
            rows.append({"module": module, "kind": kind, "import_path": str(destination),
                         "resolved_path": str(source)})
    actual = {p.relative_to(shared_library).as_posix() for p in shared_library.rglob("*")
              if p.is_symlink()}
    require(actual == {module_file(m, ".olean").as_posix()
                       for m in original_modules | subject_modules},
            "exact shared import links")
    return {"schema": "p196-cp114-shared-import-root-v1",
            "shared_root": str(shared_library), "original_imports": len(originals),
            "new_subject_destinations": len(subjects), "links": rows,
            "original_payloads_read": 0, "original_payloads_modified": 0,
            "old_source_compiles": 0, "old_proof_replays": 0}

def bounded_gzip(data, expected):
    with gzip.GzipFile(fileobj=io.BytesIO(data), mode="rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
        require(len(raw) == expected["bytes"], "gzip output size mismatch")
        require(stream.read(1) == b"", "gzip output overflow")
    verify_bytes(raw, expected, "decompressed original")
    return raw

def decode_object(transport, data, module, expected, expected_source):
    verify_bytes(data, transport["pin"], "original object transport")
    kind = transport["kind"]
    if kind == "raw":
        raw = data
    elif kind == "gzip":
        raw = bounded_gzip(data, expected)
    else:
        require(kind == "envelope", "unknown object encoding")
        spec = transport["envelope"]
        envelope = strict_json(data)
        require(envelope["schema"] == spec["schema"], "object envelope schema")
        require(envelope["module"] == module, "object envelope module")
        require(envelope["encoding"] == spec["encoding"], "object envelope encoding")
        original = envelope if spec["original_field"] is None else envelope[spec["original_field"]]
        require(all(original[k] == expected[k] for k in ("bytes", "sha256", "git_blob")),
                "object envelope original pin")
        if "source" in envelope:
            require(all(envelope["source"].get(k) == expected_source[k]
                        for k in ("bytes", "sha256", "git_blob")), "object envelope source pin")
        encoded = envelope[spec["content_field"]]
        require(isinstance(encoded, str), "object payload type")
        binary = base64.b64decode(encoded, validate=True)
        if spec["encoding"] == "base64":
            raw = binary
        else:
            require(spec["encoding"] in ("base64-gzip", "gzip+base64"), "compressed encoding")
            verify_bytes(binary, spec["compressed"], "original compressed object")
            raw = bounded_gzip(binary, expected)
    verify_bytes(raw, expected, "original object")
    return raw

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("authenticated API redirect refused")

class ReleaseRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        parsed = urllib.parse.urlsplit(newurl)
        require(parsed.scheme == "https" and parsed.hostname in {
            "github.com", "release-assets.githubusercontent.com", "objects.githubusercontent.com"
        }, "unexpected official-release redirect")
        return super().redirect_request(req, fp, code, msg, headers, newurl)

def api_json(url, maximum, token):
    require(url.startswith("https://api.github.com/repos/"), "API origin")
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "p196-cp114-six-source",
               "X-GitHub-Api-Version": "2022-11-28"}
    if token:
        headers["Authorization"] = "Bearer " + token
    started = time.monotonic()
    record = {"url": url, "status": "STARTED"}
    HTTP_CALLS.append(record)
    request = urllib.request.Request(url, headers=headers)
    try:
        with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
            raw = response.read(maximum + 1)
            require(len(raw) <= maximum, "API response size limit")
            require(response.status == 200, "API response status")
            record.update(status="COMPLETE", bytes=len(raw), elapsed_seconds=time.monotonic()-started)
            return strict_json(raw)
    except urllib.error.HTTPError as error:
        record.update(status="HTTP_ERROR", http_status=error.code,
                      response_body=error.read(8192).decode(errors="replace"),
                      elapsed_seconds=time.monotonic()-started)
        raise RuntimeError("GitHub API HTTP " + str(error.code)) from error
    except BaseException:
        record.update(status="FAILED", elapsed_seconds=time.monotonic()-started)
        raise

def git_blob(expected, token):
    require(re.fullmatch("[0-9a-f]{40}", expected["git_blob"]) is not None, "Git object ID")
    require(type(expected["bytes"]) is int and 0 <= expected["bytes"] <= 64 * 1024 * 1024,
            "Git object size limit")
    url = "https://api.github.com/repos/" + REPOSITORY + "/git/blobs/" + expected["git_blob"]
    value = api_json(url, 2 * expected["bytes"] + 131072, token)
    require(value["sha"] == expected["git_blob"] and value["size"] == expected["bytes"],
            "Git blob response identity")
    require(value["encoding"] == "base64", "Git blob response encoding")
    raw = base64.b64decode("".join(value["content"].split()), validate=True)
    verify_bytes(raw, expected, "Git blob")
    return raw

def kill_group(pid):
    try:
        os.killpg(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass

def run_process(command, cwd, env, stdout_path, stderr_path, seconds, memory, file_limit,
                log_limit=32 * 1024 * 1024):
    stdout_path.parent.mkdir(parents=True, exist_ok=True)
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
        resource.setrlimit(resource.RLIMIT_FSIZE, (file_limit, file_limit))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    start = time.monotonic()
    reason = None
    status = usage = None
    process = None
    with stdout_path.open("xb") as out, stderr_path.open("xb") as err:
        try:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err,
                                       start_new_session=True, preexec_fn=limits)
            ACTIVE.add(process.pid)
            while True:
                child, candidate, candidate_usage = os.wait4(process.pid, os.WNOHANG)
                if child:
                    status, usage = candidate, candidate_usage
                    break
                if reason is None and time.monotonic() - start > seconds:
                    reason = "WALL_TIMEOUT"
                    kill_group(process.pid)
                if reason is None and (stdout_path.stat().st_size > log_limit or
                                       stderr_path.stat().st_size > log_limit):
                    reason = "LOG_LIMIT"
                    kill_group(process.pid)
                time.sleep(0.05)
            process.returncode = os.waitstatus_to_exitcode(status)
        finally:
            if process is not None:
                if status is None:
                    kill_group(process.pid)
                    try:
                        _, status, usage = os.wait4(process.pid, 0)
                        process.returncode = os.waitstatus_to_exitcode(status)
                    except ChildProcessError:
                        pass
                ACTIVE.discard(process.pid)
    require(process is not None and status is not None and usage is not None, "missing process result")
    if reason is None and (stdout_path.stat().st_size > log_limit or stderr_path.stat().st_size > log_limit):
        reason = "LOG_LIMIT"
    return {
        "command": command, "returncode": process.returncode, "termination": reason,
        "elapsed_seconds": time.monotonic()-start, "user_seconds": usage.ru_utime,
        "system_seconds": usage.ru_stime, "peak_rss_kib": usage.ru_maxrss,
        "stdout": pin_file(stdout_path), "stderr": pin_file(stderr_path),
        "wall_limit_seconds": seconds, "address_space_limit_bytes": memory,
    }

def git_read(arguments):
    env = dict(os.environ)
    command = ["git", "-c", "core.packedGitWindowSize=1m",
               "-c", "core.packedGitLimit=32m", "-c", "pack.deltaCacheSize=8m"] + arguments
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=60, env=env)
    require(result.returncode == 0, "read-only Git command failed: " +
            " ".join(arguments[:2]) + " rc=" + str(result.returncode) +
            " stderr=" + result.stderr[:4096].decode(errors="replace"))
    require(len(result.stdout) <= 2 * 1024 * 1024, "Git metadata response limit")
    return result.stdout

def validate_activation(config_raw, cfg, root):
    require(cfg["ready"] is True, "inert configuration")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "repository identity")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "push-only workflow")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "dedicated branch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "repeat run refused")
    require(os.environ.get("GITHUB_WORKFLOW_REF") ==
            REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH, "workflow identity")
    require(hashlib.sha256(config_raw).hexdigest() == os.environ.get("P196_INPUTS_SHA256"),
            "workflow configuration digest")
    sha = os.environ["GITHUB_SHA"]
    require(re.fullmatch("[0-9a-f]{40}", sha) is not None, "run commit")
    require(git_read(["rev-parse", "HEAD"]).decode().strip() == sha, "checkout identity")
    rows = git_read(["rev-list", "--parents", "-n", "1", "HEAD"]).decode().strip().split()
    require(len(rows) == 2, "activation sole parent")
    parent = rows[1]
    parent_rows = git_read(["rev-list", "--parents", "-n", "1", parent]).decode().strip().split()
    require(len(parent_rows) == 2 and parent_rows[1] == cfg["source_stage_commit"],
            "inert source-stage parent")
    require(git_read(["rev-parse", cfg["source_stage_commit"] + "^{tree}"]).decode().strip()
            == cfg["source_stage_tree"], "source-stage tree")
    config_path = GATE + "/gate/INPUTS.json"
    previous = git_read(["show", parent + ":" + config_path])
    require(previous.count(b'"ready": false') == 1, "inert ready literal")
    require(previous.replace(b'"ready": false', b'"ready": true', 1) == config_raw,
            "activation configuration inverse")
    previous_workflow = git_read(["show", parent + ":" + WORKFLOW])
    current_workflow = (root / WORKFLOW).read_bytes()
    old_digest = hashlib.sha256(previous).hexdigest().encode()
    new_digest = hashlib.sha256(config_raw).hexdigest().encode()
    require(previous_workflow.count(old_digest) == 1, "inert workflow digest")
    require(previous_workflow.replace(old_digest, new_digest, 1) == current_workflow,
            "activation workflow inverse")
    changed = git_read(["diff", "--name-status", parent, sha]).decode().splitlines()
    require(sorted(changed) == sorted(["M\t" + config_path, "M\t" + WORKFLOW]),
            "activation exact two paths")
    return {"commit": sha, "parent": parent, "stage": cfg["source_stage_commit"],
            "stage_tree": cfg["source_stage_tree"], "ready_only_inverse": True,
            "workflow_hash_only_inverse": True, "run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": 1}

def graph_order(graph, subjects):
    visiting, visited = set(), set()
    def visit(module):
        if module in ("Std", "Lean", "Init") or module.startswith(("Std.", "Lean.", "Init.")):
            return
        require(MODULE_RE.fullmatch(module) is not None and module in graph, "missing import row")
        require(module not in visiting, "cyclic import graph")
        if module in visited:
            return
        visiting.add(module)
        for dependency in graph[module]:
            visit(dependency)
        visiting.remove(module)
        visited.add(module)
    for module in subjects:
        visit(module)
    positions = {m: n for n, m in enumerate(subjects)}
    for module in subjects:
        for dependency in graph[module]:
            if dependency in positions:
                require(positions[dependency] < positions[module], "subject dependency order")
    return visited

def validate_scope(manifest):
    require(manifest["schema"] == "p196-persistent-column304-original-import-restoration-v1", "restoration schema")
    require(manifest["status"] == "FROZEN_304_SOURCE_VERIFICATION_WITH_EXACT_ORIGINALS",
            "restoration status")
    subjects = manifest["subjects"]
    require([(x["module"], x["source"]["git_blob"]) for x in subjects] == list(SUBJECTS),
            "exact304 source identities")
    require(sum(len(x["axiom_commands"]) for x in subjects) == 1371, "1371 source axiom commands")
    require({x["module"]: x["prior_status"] for x in subjects} == SUBJECT_PRIOR_STATUS,
            "304 uninvoked source identities")
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "exact authentication basis and selected original modules")
    originals = manifest["original_objects"]
    foundation = manifest["foundation_bundle"]["selected"]
    require(len(originals) == 153 and len(foundation) == 104, "exact original-object partition")
    reused = {r["module"]: r for r in originals if r["module"] in ALL_REUSED_OFFICIAL_OBJECTS}
    require(set(reused) == set(SELECTED_OFFICIAL_MODULES), "exact two selected historical-four originals")
    for module in SELECTED_OFFICIAL_MODULES:
        expected, row = ALL_REUSED_OFFICIAL_OBJECTS[module], reused[module]
        require(row["source"] == expected["source"] and row["object"] == expected["object"] and
                row["transport"] == ALL_REUSED_OFFICIAL_TRANSPORTS[module],
                "immutable original-success import binding")
    require(manifest["selected_std2_modules"] == [STD2_MODULE] and
            [r["module"] for r in originals if r["module"] == STD2_MODULE] == [STD2_MODULE],
            "exact selected Std2 original partition")
    require(manifest["selected_recent_modules"] == RECENT_INSTALL_MODULES and
            sorted(r["module"] for r in originals if r["module"] in RECENT_INSTALL_MODULES)
            == RECENT_INSTALL_MODULES, "exact7 selected historical recent originals")
    require(isinstance(NATIVE195_API_PIN, dict) and
            manifest["native195_originals_api"] == NATIVE195_API_PIN and
            manifest["native195_restoration_basis"] == NATIVE195_RESTORATION_BASIS,
            "final original195 API and immutable basis are required")
    require(manifest["selected_native195_modules"] == NATIVE195_SELECTED_MODULES and
            sorted(r["module"] for r in originals if r["module"] in NATIVE195_SELECTED_MODULES)
            == NATIVE195_SELECTED_MODULES, "exact106 original195 restoration partition")
    restored = [x["module"] for x in originals + foundation]
    require(len(set(restored)) == 257 and not set(restored).intersection(dict(SUBJECTS)),
            "no subject preexisting object")
    reached = graph_order(manifest["imports"], list(dict(SUBJECTS)))
    require(reached == set(restored) | set(dict(SUBJECTS)) and len(reached) == 561,
            "exact transitive import closure")
    expected_scope = {"subjects": 304, "original_dependencies": 257, "accepted191_dependencies": 104,
        "other_original_dependencies": 153, "total_modules": 561, "new_source_axiom_commands": 1371,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_object_keys_recomputed": 0,
        "diagnostic_object_adoption": 0, "ledger_adoption": False, "canonical_acceptance": False}
    require(manifest["scope"] == expected_scope, "fixed verification scope")
    limits = manifest["limits"]
    require(limits["per_subject_wall_seconds"] == 1200 and
            limits["per_subject_address_space_bytes"] == 6442450944 and
            limits["per_subject_log_bytes"] == 33554432 and
            limits["per_subject_file_bytes"] == 67108864, "unchanged subject limits")
    return restored

def authenticate_reused_official(manifest, original, authentication):
    require(manifest["prior_official"]["result"] == PRIOR_OFFICIAL_RESULT and
            manifest["prior_official"]["authentication"] == PRIOR_OFFICIAL_AUTHENTICATION and
            manifest["prior_official"]["custody"]["retained_commit"] ==
            "a72ef951376adce3ac8b90fc1cb84d4c59e8b224", "retained official metadata provenance")
    require(original["schema"] == "p196-cp114-six-source-verification-result-v1" and
            original["status"] == "SUBJECT_FAILURES_PRESERVED", "prior official result status")
    require(original["activation"]["commit"] == "3e4d9e13fb06b5d84cefc01440023bce7bf368a8" and
            original["activation"]["run_id"] == "51898050315" and
            original["activation"]["run_attempt"] == 1, "prior official run identity")
    require(original["official_subjects"] == 6 and original["native_invocations"] == 5 and
            original["restored_original_count"] == 219, "prior official counts")
    require(original["original_labeled_local_outcome"] == "UNKNOWN" and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False,
            "prior official acceptance boundary")
    require(all(type(original[k]) is int and original[k] == 0 for k in
                ("old_source_compiles", "old_proof_replays", "old_kernel_object_keys_recomputed",
                 "original_actions_artifact_downloads")), "prior official no-repeat boundary")
    require(authentication["schema"] == "p196-cp114-two-official-original-objects-intake-v1" and
            authentication["status"] == "TWO_ORIGINAL_SUCCESSFUL_OBJECTS_PRESERVED_NOT_REPLAYED",
            "original authentication schema")
    require(authentication["run_id"] == 51898050315 and authentication["job_id"] == 160454741634 and
            authentication["source_result"] == PRIOR_OFFICIAL_RESULT, "original authentication binding")
    require(authentication["original_labeled_local_outcome"] == "UNKNOWN" and
            authentication["native_invocations_by_custodian"] == 0 and
            authentication["old_foundation_payload_reads_by_custodian"] == 0 and
            authentication["canonical_acceptance"] is False and authentication["ledger_changed"] is False,
            "original authentication custody boundary")
    subjects = {r["module"]: r for r in original["subjects"]}
    authenticated = {r["module"]: r for r in authentication["objects"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    require(len(original["subjects"]) == len(subjects) == 6 and
            len(authentication["objects"]) == len(authenticated) == 2,
            "unique prior official records")
    require(set(authenticated) == set(REUSED_OFFICIAL_OBJECTS) and
            original["successful_subjects"] == sorted(REUSED_OFFICIAL_OBJECTS),
            "exact two prior official successes")
    require(sum(r["status"] == "OFFICIAL_COMPILE_FAILED" for r in subjects.values()) == 3 and
            sum(r["status"] == "BLOCKED_BY_FAILED_SUBJECT" for r in subjects.values()) == 1,
            "three failures and one uninvoked subject preserved")
    records = []
    for module, expected in REUSED_OFFICIAL_OBJECTS.items():
        row, bound, restored = subjects[module], authenticated[module], originals[module]
        require(row["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                row["source_git_blob"] == expected["source"]["git_blob"] and
                row["source"] == bound["source"] == restored["source"] == expected["source"],
                "exact successful source")
        require(row["object"] == row["retained_original_object"] == bound["object"] ==
                restored["object"] == expected["object"], "exact successful original object")
        require(restored["transport"] == REUSED_OFFICIAL_TRANSPORTS[module],
                "successful object uses only its retained raw bytes")
        require(row["execution"] == bound["original_execution"] == restored["original_execution"],
                "complete original cost record")
        require(restored["printed_axioms"] == row["axioms"] and
                restored["original_run_id"] == 51898050315 and
                restored["original_job_id"] == 160454741634 and
                restored["source_result"] == PRIOR_OFFICIAL_RESULT and
                restored["new_compile_requested"] is False and
                restored["proof_replay_requested"] is False, "original-only appended import record")
        process = row["execution"]
        require(process["returncode"] == 0 and process["termination"] is None and
                process["elapsed_seconds"] == expected["elapsed_seconds"] and
                process["wall_limit_seconds"] == 1200 and
                process["address_space_limit_bytes"] == 6442450944, "original successful execution")
        require(row["axioms"] == bound["printed_axioms"] and
                len(row["axioms"]) == len(expected["axiom_commands"]), "retained original axiom records")
        for printed, command in zip(row["axioms"], expected["axiom_commands"]):
            name = module.removeprefix("P196.") + "." + command
            require(printed["declaration"] == name or printed["declaration"].endswith("." + name),
                    "retained axiom declaration")
            require(set(printed["axioms"]) <= ALLOWED_AXIOMS, "retained permitted axioms")
        require(bound["lossless_envelope_checked"] is True and
                bound["duplicate_output_copy_exact"] is True and
                bound["new_compile_in_intake"] is False and bound["replayed"] is False,
                "successful original custody evidence")
        records.append({"module": module, "source": expected["source"], "object": expected["object"],
                        "original_execution": process, "printed_axioms": row["axioms"],
                        "original_envelope": bound["envelope_pin"], "recompiled": False,
                        "proof_replayed": False})
    require(not set(REUSED_OFFICIAL_OBJECTS).intersection(dict(SUBJECTS)),
            "successful subjects excluded from invocation schedule")
    return {"schema": "p196-cp114-two-official-originals-reuse-v1",
            "status": "EXACT_TWO_OFFICIAL_ORIGINALS_AUTHENTICATED",
            "original_run_id": 51898050315, "original_job_id": 160454741634,
            "result": PRIOR_OFFICIAL_RESULT, "authentication": PRIOR_OFFICIAL_AUTHENTICATION,
            "objects": records, "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def authenticate_current_official(manifest, original, authentication, earlier):
    prior = manifest["prior_official"]
    require(prior["result"] == CURRENT_OFFICIAL_RESULT and
            prior["authentication"] == CURRENT_OFFICIAL_AUTHENTICATION and
            prior["custody"]["retained_commit"] ==
            "b3d327e42af68c6d64936a71d58790780e730047",
            "current retained official metadata provenance")
    require(prior["previous_prior_official"]["result"] == PRIOR_OFFICIAL_RESULT and
            prior["previous_prior_official"]["authentication"] == PRIOR_OFFICIAL_AUTHENTICATION,
            "earlier official provenance retained")
    require(original["schema"] == "p196-cp114-remaining-four-verification-result-v1" and
            original["status"] == "SUBJECT_FAILURES_PRESERVED", "current official result status")
    require(original["activation"]["commit"] == "fd27ffcf4c567c74603a43d1b8cd121e6bfd7ed4" and
            original["activation"]["run_id"] == "51901969723" and
            original["activation"]["run_attempt"] == 1, "current official run identity")
    require(original["official_subjects"] == 4 and original["native_invocations"] == 3 and
            original["restored_original_count"] == 221 and
            original["restored_prior_official_success_count"] == 2, "current original counts")
    require(original["reused_official_originals"] == earlier, "complete earlier same-object lineage")
    require(original["subjects"] == prior["third_run"]["subject_rows"],
            "complete current failure and success costs")
    require(original["original_labeled_local_outcome"] == "UNKNOWN" and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False,
            "current official acceptance boundary")
    require(all(type(original[k]) is int and original[k] == 0 for k in
                ("old_source_compiles", "old_proof_replays", "old_kernel_object_keys_recomputed",
                 "original_actions_artifact_downloads")), "current official no-repeat boundary")
    require(authentication["schema"] == "p196-cp114-native4-single-reader-custody-authentication-v1" and
            authentication["status"] == "PASS_EXACT_SELECTED_ORIGINAL_BYTES_AND_COMPLETE_OPAQUE_ARCHIVE",
            "current single-reader authentication schema")
    auth_original = authentication["original"]
    require(auth_original["head"] == original["activation"]["commit"] and
            auth_original["run_id"] == 51901969723 and auth_original["run_attempt"] == 1 and
            auth_original["job_id"] == 160467294160 and
            auth_original["result"] == CURRENT_OFFICIAL_RESULT and
            auth_original["artifact"]["artifact_id"] == 17893832408,
            "current authentication source binding")
    require(authentication["reader"]["head"] == "2f528dcb8f06ef3f4bc2c70fa3d6f9a6a01e3128" and
            authentication["reader"]["run_id"] == 51903910033 and
            authentication["reader"]["job_id"] == 160473499966 and
            authentication["reader"]["run_attempt"] == 1 and
            authentication["reader"]["conclusion"] == "success", "sole successful reader")
    require(authentication["original_four_subjects"] == original["subjects"] and
            authentication["original_labeled_local_outcome"] == "UNKNOWN",
            "current original rows preserved")
    require(authentication["original_artifact_acquisition_attempts"] == 1 and
            authentication["original_archive_passes"] == 1 and
            authentication["full_original_archive_retained"] is True and
            authentication["all_original_members_stored_as_separate_git_blobs"] is False and
            authentication["selected_original_members_stored_as_separate_git_blobs"] == 3,
            "single original acquisition and selected-copy boundary")
    require(all(type(authentication[k]) is int and authentication[k] == 0 for k in
                ("additional_archive_passes", "inner_archive_opens", "source_compiles_during_custody",
                 "proof_replays_during_custody", "old_kernel_object_keys_recomputed")) and
            authentication["canonical_acceptance"] is False and
            authentication["ledger_changed"] is False, "current custody no-repeat boundary")
    subjects = {r["module"]: r for r in original["subjects"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    selected = {r["path"]: r for r in authentication["selected_original_members"]}
    require(len(subjects) == len(original["subjects"]) == 4 and
            len(selected) == len(authentication["selected_original_members"]) == 3,
            "unique current original records")
    require(original["successful_subjects"] == sorted(CURRENT_REUSED_OFFICIAL_OBJECTS) and
            sum(r["status"] == "OFFICIAL_COMPILE_FAILED" for r in subjects.values()) == 1 and
            sum(r["status"] == "BLOCKED_BY_FAILED_SUBJECT" for r in subjects.values()) == 1,
            "two current successes, one failure and one uninvoked subject")
    records = []
    for module, expected in CURRENT_REUSED_OFFICIAL_OBJECTS.items():
        row, restored = subjects[module], originals[module]
        path = "raw/p196-cp114-six-source-evidence/subjects/" + module + "/ORIGINAL.olean.bin"
        require(row["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                row["source_git_blob"] == expected["source"]["git_blob"] and
                row["source"] == restored["source"] == expected["source"],
                "current successful source")
        require(row["object"] == row["retained_original_object"] ==
                restored["object"] == expected["object"] and
                selected.get(path) == {"path": path, **expected["object"]},
                "current successful original raw object")
        require(restored["transport"] == CURRENT_REUSED_OFFICIAL_TRANSPORTS[module] and
                restored["source_result"] == CURRENT_OFFICIAL_RESULT and
                restored["original_run_id"] == 51901969723 and
                restored["original_job_id"] == 160467294160 and
                restored["new_compile_requested"] is False and
                restored["proof_replay_requested"] is False, "current original-only import")
        require(row["execution"] == restored["original_execution"] and
                row["axioms"] == restored["printed_axioms"], "current original full cost and axiom rows")
        process = row["execution"]
        require(process["returncode"] == 0 and process["termination"] is None and
                process["elapsed_seconds"] == expected["elapsed_seconds"] and
                process["wall_limit_seconds"] == 1200 and
                process["address_space_limit_bytes"] == 6442450944, "current successful execution")
        require(len(row["axioms"]) == len(expected["axiom_commands"]), "current original axiom count")
        for printed, command in zip(row["axioms"], expected["axiom_commands"]):
            name = module.removeprefix("P196.") + "." + command
            require(printed["declaration"] == name or printed["declaration"].endswith("." + name),
                    "current original axiom declaration")
            require(set(printed["axioms"]) <= ALLOWED_AXIOMS, "current retained permitted axioms")
        records.append({"module": module, "source": expected["source"], "object": expected["object"],
                        "original_execution": process, "printed_axioms": row["axioms"],
                        "original_raw_member": selected[path], "recompiled": False,
                        "proof_replayed": False})
    failed = next(r for r in subjects.values() if r["status"] == "OFFICIAL_COMPILE_FAILED")
    failed_path = "raw/p196-cp114-six-source-evidence/subjects/" + failed["module"] + "/STDOUT.txt"
    require(selected.get(failed_path) == {"path": failed_path, **failed["execution"]["stdout"]},
            "exact failed-source diagnostic retained")
    combined = earlier["objects"] + records
    require(len(combined) == 4 and {r["module"] for r in combined} == set(ALL_REUSED_OFFICIAL_OBJECTS) and
            not set(ALL_REUSED_OFFICIAL_OBJECTS).intersection(dict(SUBJECTS)),
            "all four successes excluded from invocation")
    return {"schema": "p196-cp114-four-official-originals-reuse-v1",
            "status": "EXACT_FOUR_OFFICIAL_ORIGINALS_AUTHENTICATED",
            "earlier_reuse": earlier,
            "current_original_run_id": 51901969723, "current_original_job_id": 160467294160,
            "current_result": CURRENT_OFFICIAL_RESULT,
            "current_authentication": CURRENT_OFFICIAL_AUTHENTICATION,
            "objects": combined, "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def select_official_originals(manifest, basis, authenticated):
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "selected official-original contract")
    require(manifest["prior_official"] == basis["prior_official"],
            "complete original verification and failure histories")
    require(authenticated["schema"] == "p196-cp114-four-official-originals-reuse-v1" and
            authenticated["status"] == "EXACT_FOUR_OFFICIAL_ORIGINALS_AUTHENTICATED" and
            authenticated["new_compile_count"] == 0 and authenticated["proof_replay_count"] == 0 and
            authenticated["canonical_acceptance"] is False and authenticated["ledger_changed"] is False,
            "verified historical four-original receipt")
    records = {r["module"]: r for r in authenticated["objects"]}
    require(len(authenticated["objects"]) == 4 and set(records) == set(ALL_REUSED_OFFICIAL_OBJECTS),
            "historical receipt exact four originals")
    originals = {r["module"]: r for r in manifest["original_objects"]}
    previous = {r["module"]: r for r in basis["original_objects"]}
    require(len(originals) == len(manifest["original_objects"]) and
            set(originals).intersection(ALL_REUSED_OFFICIAL_OBJECTS) == set(SELECTED_OFFICIAL_MODULES),
            "exact selected historical-four objects for installation")
    selected = []
    for module in SELECTED_OFFICIAL_MODULES:
        row, expected = originals[module], ALL_REUSED_OFFICIAL_OBJECTS[module]
        require(row == previous[module], "complete selected original metadata unchanged")
        record = records[module]
        require(record["source"] == expected["source"] and record["object"] == expected["object"] and
                record["original_execution"] == row["original_execution"] and
                record["printed_axioms"] == row["printed_axioms"] and
                record["original_execution"]["elapsed_seconds"] == expected["elapsed_seconds"] and
                record["recompiled"] is False and record["proof_replayed"] is False,
                "selected original source, object, audit and measured cost")
        require(row["transport"] == ALL_REUSED_OFFICIAL_TRANSPORTS[module] and
                row["new_compile_requested"] is False and row["proof_replay_requested"] is False,
                "selected original transport without recompile")
        selected.append(record)
    require(not set(SELECTED_OFFICIAL_MODULES).intersection(dict(SUBJECTS)),
            "selected original must not be a subject")
    return {"schema": "p196-five-roots-next-column-two-selected-historical-originals-v1",
            "status": "TWO_SELECTED_HISTORICAL_ORIGINALS_AUTHENTICATED",
            "authentication_basis": OFFICIAL_AUTHENTICATION_BASIS,
            "selected_modules": list(SELECTED_OFFICIAL_MODULES),
            "objects": selected, "historical_originals_authenticated": 4,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def authenticate_std2_original(manifest, metadata):
    require(set(metadata) == set(STD2_METADATA_PINS), "exact six staged Std2 metadata records")
    api = metadata["STD2_CONSUMER_API.json"]
    require(api["schema"] == "p196-clock-boundary-seven-std2-consumer-api-v1" and
            api["status"] == "FROZEN_METADATA_ONLY_CONSUMER_FIELDS", "Std2 consumer schema/status")
    prior = api["prior_std2_verification"]
    expected_row = api["appended_original_object"]
    require(api["selected_std2_modules"] == [STD2_MODULE] and
            api["selected_official_modules"] == [], "Std2 singleton and empty old selector")
    require(manifest["prior_std2_verification"] == prior and
            manifest["selected_std2_modules"] == [STD2_MODULE] and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "exact Std2 manifest descriptors with separately checked current historical selection")
    require(prior["schema"] == "p196-clock-boundary-seven-prior-std2-verification-v1" and
            prior["run_id"] == 51963935036 and prior["run_attempt"] == 1 and
            prior["job_id"] == 160663261280 and
            prior["head_sha"] == "faf98bfcf1a09a63f05a9e70a5a0196ebb468cbc",
            "exact original Std2 run identity")
    require(prior["selected_modules"] == [STD2_MODULE] and
            prior["raw_decode_required_before_reuse"] is True and
            prior["raw_decode_completed"] is False and
            prior["new_compile_requested"] is False and prior["proof_replay_requested"] is False,
            "Std2 raw verification remains a mandatory pending installation gate")
    require(prior["result"] == STD2_METADATA_PINS["STD2_RESULT.json"] and
            prior["authentication"] == STD2_METADATA_PINS["STD2_AUTHENTICATION.json"],
            "Std2 original result/authentication pins")
    custody = prior["custody"]
    require(custody["commit"] == "4db57b6240f01fe85b3281374e5152230eaf345e" and
            custody["tree"] == "f930d903a9d75563b8935129078edc8259b9adff" and
            custody["sole_parent"] == prior["head_sha"] and
            custody["prefix"] == "research/checkpoints/494839-clock-zero-std-source-verification/evidence/51963935036/inline" and
            custody["reference"] == "research/494839-clock-zero-std-evidence-51963935036",
            "exact published Std2 custody")
    require(custody["retention"] == STD2_METADATA_PINS["STD2_RETENTION.json"] and
            custody["root_review"] == STD2_METADATA_PINS["STD2_ROOT_REVIEW.json"] and
            custody["publication"] == STD2_METADATA_PINS["STD2_PUBLICATION.json"],
            "Std2 custody metadata pins")
    original = metadata["STD2_RESULT.json"]
    auth = metadata["STD2_AUTHENTICATION.json"]
    retention = metadata["STD2_RETENTION.json"]
    review = metadata["STD2_ROOT_REVIEW.json"]
    publication = metadata["STD2_PUBLICATION.json"]
    require(original["schema"] == "p196-clock-zero-std-source-verification-result-v1" and
            original["status"] == "TWO_NEW_CLOCK_ZERO_STD_SOURCE_OFFICIAL_VERIFICATION_PASS" and
            original["activation"]["commit"] == prior["head_sha"] and
            original["activation"]["run_id"] == str(prior["run_id"]) and
            original["activation"]["run_attempt"] == 1, "Std2 original successful invocation")
    require(original["official_subjects"] == 2 and original["native_invocations"] == 2 and
            original["completed_process_records"] == 2 and
            original["native_invocations_count_is_lower_bound"] is False and
            original["started_without_final_process_record"] == [], "two completed original processes")
    require(original["old_source_compiles"] == 0 and original["old_proof_replays"] == 0 and
            original["old_kernel_object_keys_recomputed"] == 0 and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False,
            "Std2 original scope qualifications")
    require(auth["schema"] == "p196-clock-zero-std-original-outcome-authentication-v1" and
            auth["status"] == "TWO_ORIGINAL_NATIVE_PASSES_AND_ALL_RETAINED_TEXT_AUTHENTICATED_RAW_DECODE_PENDING" and
            auth["passed"] == 46 and auth["failed"] == 0, "Std2 full original authentication")
    require(retention["schema"] == "p196-clock-zero-std-original-inline-custody-v1" and
            retention["status"] == "TWO_ORIGINAL_NATIVE_PASSES_RETAINED_RAW_DECODE_PENDING",
            "Std2 exact retained original manifest")
    for data in (auth, retention):
        require(all(data[k] == prior[k] for k in ("run_id", "run_attempt", "job_id", "head_sha")),
                "Std2 original metadata run identity")
        require(data["original_result"] == prior["result"], "Std2 original result binding")
    require(retention["authentication"] == prior["authentication"] and
            retention["sole_parent"] == prior["head_sha"] and
            retention["owned_prefix"] == custody["prefix"] and
            retention["proposed_reference"] == custody["reference"] and
            retention["counts"]["owned_files_including_this_manifest"] == 36 and
            len(retention["files"]) == 35, "Std2 exact custody path set")
    require(review["schema"] == "P196.std2-original-custody-independent-root-review.v1" and
            review["status"] == "PASS_EXACT_CUSTODY_SAFE_TO_PUBLISH_NO_RAW_REUSE" and
            review["passed"] == 96 and review["failed"] == 0, "Std2 independent custody review")
    require(publication["schema"] == "p196-clock-zero-std-original-custody-publication-v1" and
            publication["status"] == "PUBLISHED_EXACT_RESEARCH_EVIDENCE_REFERENCE" and
            publication["one_create_attempt"] is True and publication["create_tool_error"] is False,
            "Std2 exact reference publication")
    for data in (review["candidate"], publication):
        require(all(data[k] == custody[k] for k in ("commit", "tree", "sole_parent", "reference")) and
                data["owned_prefix"] == custody["prefix"] and data["owned_files"] == 36 and
                data["added"] == 36 and data["modified"] == 0 and data["deleted"] == 0 and
                data["outside_changes"] == 0, "Std2 reviewed/published immutable boundary")
    require(publication["final_reference_readback"]["ref"] == "refs/heads/" + custody["reference"] and
            publication["final_reference_readback"]["object"]["type"] == "commit" and
            publication["final_reference_readback"]["object"]["sha"] == custody["commit"] and
            publication["manifest"] == custody["retention"] and
            publication["independent_root_review"] == custody["root_review"] and
            publication["original_result"] == prior["result"] and
            publication["authentication"] == prior["authentication"],
            "Std2 exact final reference and metadata readbacks")
    require(publication["raw_gzip_decodes"] == 0 and publication["raw_installs"] == 0 and
            publication["old_proof_replays"] == 0 and publication["new_native_invocations"] == 0 and
            review["raw_gzip_decodes"] == 0 and review["raw_installs"] == 0,
            "historical raw-install qualifications preserved")
    successes = prior["original_successes"]
    modules = ["P196.W20ScalarT240.ClockZeroTwoRowSuffixFinite", STD2_MODULE]
    require([r["module"] for r in successes] == modules and
            [r["module"] for r in original["subjects"]] == modules and
            original["successful_subjects"] == sorted(modules) and
            original["verified_subjects"] == sorted(modules), "both exact original successes retained")
    require(len(auth["objects"]) == 2 and len(retention["objects"]) == 2,
            "Std2 original authentication/manifest cardinality")
    for index, expected in enumerate(successes):
        row = original["subjects"][index]
        authenticated = auth["objects"][index]
        retained = retention["objects"][index]
        require(row["module"] == expected["module"] and
                row["status"] == expected["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                row["source"] == expected["source"] and row["source_git_blob"] == expected["source"]["git_blob"] and
                row["object"] == row["retained_original_object"] == expected["original_object"] and
                row["execution"] == expected["execution"] and row["axioms"] == expected["axioms"],
                "full Std2 source/object/original cost/axiom binding")
        require(row["execution"]["returncode"] == 0 and row["execution"]["termination"] is None and
                row["execution"]["wall_limit_seconds"] == 1200 and
                row["execution"]["address_space_limit_bytes"] == 6442450944,
                "Std2 original process success and unchanged limits")
        for key in ("module", "source", "status", "original_object", "original_envelope",
                    "compressed_gzip", "execution", "axioms", "raw_bounded_decode", "raw_object_installed"):
            require(authenticated[key] == expected[key] and retained[key] == expected[key],
                    "full retained Std2 provenance " + key)
        require(expected["raw_bounded_decode"] == "PENDING_BEFORE_INSTALLATION_OR_REUSE" and
                expected["raw_object_installed"] is False, "Std2 original decode status remains historical")
        require(len(row["retained_log_copies"]) == 3 and
                row["retained_log_copies"][2]["whole"] == expected["original_envelope"] and
                row["retained_log_copies"][2]["status"] == "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "Std2 original envelope fully retained")
        for key, retained_key in (("committed_gzip", "compressed_gzip"),
                                  ("committed_envelope", "original_envelope")):
            locator = expected[key]
            require(locator["ref"] == custody["commit"] and
                    locator["path"] == custody["prefix"] + "/" + retained["paths"][retained_key] and
                    {k: locator[k] for k in ("git_blob", "bytes", "sha256")} == expected[retained_key],
                    "Std2 exact committed original byte location")
    originals = manifest["original_objects"]
    chosen = [r for r in originals if r["module"] == STD2_MODULE]
    require(chosen == [expected_row] and
            expected_row["source"] == successes[1]["source"] and
            expected_row["object"] == successes[1]["original_object"] and
            expected_row["original_execution"] == successes[1]["execution"] and
            expected_row["printed_axioms"] == successes[1]["axioms"],
            "only selected Std2 exact original row and all original costs")
    require(expected_row["transport"]["kind"] == "gzip" and
            expected_row["transport"]["pin"] == successes[1]["compressed_gzip"] and
            expected_row["transport"]["retained_commit"] == custody["commit"] and
            expected_row["transport"]["retained_path"] == successes[1]["committed_gzip"]["path"] and
            expected_row["transport"]["custody_manifest"] == custody["retention"] and
            expected_row["transport"]["authentication"] == prior["authentication"],
            "selected Std2 immutable gzip restoration transport")
    require(expected_row["bounded_gzip_and_raw_verification_required"] is True and
            expected_row["raw_bounded_decode"] == "PENDING_BEFORE_INSTALLATION_OR_REUSE" and
            expected_row["raw_object_installed"] is False and
            expected_row["new_compile_requested"] is False and
            expected_row["proof_replay_requested"] is False, "Std2 mandatory raw gate before installation")
    require(not set(modules).intersection(dict(SUBJECTS)) and
            modules[0] not in {r["module"] for r in originals + manifest["foundation_bundle"]["selected"]},
            "no original Std2 rebuild and no unneeded two-row installation")
    require(len(successes[1]["axioms"]) == 4 and all(not x["axioms"] for x in successes[1]["axioms"]),
            "four original empty axiom audits")
    return {"schema": "p196-clock-boundary-seven-std2-original-authentication-v1",
            "status": "EXACT_SELECTED_STD2_ORIGINAL_METADATA_AUTHENTICATED_RAW_DECODE_PENDING",
            "original_run_id": prior["run_id"], "original_run_attempt": 1,
            "original_job_id": prior["job_id"], "original_head_sha": prior["head_sha"],
            "selected_modules": [STD2_MODULE], "original_source": expected_row["source"],
            "original_object": expected_row["object"], "original_execution": expected_row["original_execution"],
            "original_axioms": expected_row["printed_axioms"], "transport": expected_row["transport"],
            "custody": custody, "historical_original_successes_preserved": 2,
            "raw_decode_completed": False, "raw_object_installed": False,
            "new_compile": False, "proof_replay": False, "canonical_acceptance": False}


def authenticate_recent_originals(manifest, api, metadata):
    require(api["schema"] == "p196-five-roots-next-column-recent-originals-api-v1" and
            api["status"] == "FROZEN_65_ORIGINALS_ONLY_NO_RECOMPILE",
            "recent original API identity")
    require(api["selected_modules"] == RECENT_SELECTED_MODULES and
            manifest["selected_recent_modules"] == RECENT_SELECTED_MODULES,
            "exact65 restoration-only originals")
    require(set(metadata) == set(api["metadata_bindings"]),
            "complete staged recent-original metadata")
    batches = api["batches"]
    require(set(batches) == {"native7", "std58", "phase27", "global96"},
            "exact four recent original histories")
    require(manifest["prior_recent_verifications"] == batches and
            manifest["recent_originals"] == api["original_objects"],
            "complete recent-original history and row preservation")
    originals = {row["module"]: row for row in manifest["original_objects"]}
    selected = {row["module"]: row for row in api["original_objects"]}
    require(len(api["original_objects"]) == len(selected) == 65 and
            sorted(selected) == RECENT_SELECTED_MODULES,
            "unique recent-original rows")
    require(all(originals.get(module) == row for module, row in selected.items()),
            "all selected recent rows equal current restoration")
    require(not set(selected).intersection(dict(SUBJECTS)),
            "successful original source must never be invoked")
    expected_counts = {"native7": 5, "std58": 58, "phase27": 1, "global96": 1}
    seen = set()
    records = []
    for batch_name in ("native7", "std58", "phase27", "global96"):
        batch = batches[batch_name]
        modules = batch["modules"]
        require(modules == sorted(set(modules)) and
                len(modules) == expected_counts[batch_name] and not seen.intersection(modules),
                "exact disjoint original batch selection")
        require(set(modules) <= set(selected), "unknown recent original")
        seen.update(modules)
        filename = batch["result_file"]
        require(filename in metadata and
                batch["original_result"] == api["metadata_bindings"][filename],
                "original result metadata identity")
        result = metadata[filename]
        require(result["canonical_acceptance"] is False and result["ledger_changed"] is False and
                result["old_source_compiles"] == 0 and result["old_proof_replays"] == 0,
                "original qualification and no historical rebuild")
        rows = {row["module"]: row for row in result["subjects"]}
        require(len(rows) == len(result["subjects"]), "unique original result subjects")
        expected_status = ("LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS" if batch_name == "std58"
                           else "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS")
        require(batch["expected_subject_status"] == expected_status,
                "local and official original outcomes remain distinct")
        custody = batch["custody"]
        require(re.fullmatch(r"[0-9a-f]{40}", custody["commit"]) is not None,
                "immutable recent original custody commit")
        custody_prefix = safe_name(custody["prefix"])
        for module in modules:
            row = selected[module]
            original = rows[module]
            require(original["status"] == expected_status and
                    original["source"] == row["source"] and
                    original["object"] == original["retained_original_object"] == row["object"] and
                    original["execution"] == row["original_execution"] and
                    original["axioms"] == row["printed_axioms"],
                    "complete original source/object/cost/axiom identity")
            execution = row["original_execution"]
            require(execution["returncode"] == 0 and execution["termination"] is None and
                    execution["wall_limit_seconds"] == 1200 and
                    execution["address_space_limit_bytes"] == 6442450944,
                    "original successful bounded process")
            require(row["new_compile_requested"] is False and
                    row["proof_replay_requested"] is False and
                    isinstance(row["qualification"], str) and row["qualification"],
                    "original-only reuse and preserved qualification")
            for audit in row["printed_axioms"]:
                require(isinstance(audit["declaration"], str) and audit["declaration"] and
                        set(audit["axioms"]) <= ALLOWED_AXIOMS,
                        "original permitted printed axiom record")
            transport = row["transport"]
            require(transport["retained_commit"] == custody["commit"] and
                    safe_name(transport["retained_path"]).startswith(custody_prefix + "/") and
                    transport["kind"] == ("raw" if batch_name == "phase27" else "gzip"),
                    "exact immutable original transport class and location")
            require(0 < row["object"]["bytes"] <= 67108864,
                    "bounded original object identity")
            if batch_name == "std58":
                require(result["status"] == "LOCAL_QUALIFIED_STD58_PASS" and
                        result["official_hosted_acceptance"] is False and
                        row["qualification"] == result["qualification"],
                        "local distribution qualification is not promoted")
            records.append({"module": module, "source": row["source"], "object": row["object"],
                "original_execution": execution, "printed_axioms": row["printed_axioms"],
                "original_status": original["status"],
                "original_source_changed": original.get("source_changed"),
                "qualification": row["qualification"], "transport": transport,
                "batch": batch_name, "raw_verification_completed": False,
                "new_compile": False, "proof_replay": False})
    require(seen == set(RECENT_SELECTED_MODULES), "complete65 original metadata coverage")
    return {"schema": "p196-five-roots-next-column-recent-original-authentication-v1",
            "status": "EXACT_65_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
            "selected_modules": RECENT_SELECTED_MODULES, "objects": records,
            "batch_counts": expected_counts, "original_costs_unchanged": True,
            "local_qualifications_preserved": True, "raw_verification_completed": False,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}


def select_recent_originals(manifest, basis, authenticated):
    require(manifest["selected_recent_modules"] == RECENT_INSTALL_MODULES,
            "exact7 physically selected recent originals")
    require(manifest["prior_recent_verifications"] == basis["prior_recent_verifications"] and
            manifest["recent_originals"] == basis["recent_originals"] and
            manifest["recent_originals_api"] == basis["recent_originals_api"] and
            manifest["recent_metadata_bindings"] == basis["recent_metadata_bindings"],
            "complete65 historical metadata remains exact")
    require(authenticated["schema"] == "p196-five-roots-next-column-recent-original-authentication-v1" and
            authenticated["status"] == "EXACT_65_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING" and
            authenticated["selected_modules"] == RECENT_SELECTED_MODULES,
            "unchanged full65 authenticator receipt")
    previous = {r["module"]: r for r in basis["original_objects"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    records = {r["module"]: r for r in authenticated["objects"]}
    require(len(records) == len(authenticated["objects"]) == 65,
            "complete unique65 historical records")
    selected = []
    for module in RECENT_INSTALL_MODULES:
        require(originals[module] == previous[module],
                "selected historical original row unchanged")
        record = records[module]
        require(record["source"] == originals[module]["source"] and
                record["object"] == originals[module]["object"] and
                record["original_execution"] == originals[module]["original_execution"] and
                record["printed_axioms"] == originals[module]["printed_axioms"] and
                record["transport"] == originals[module]["transport"] and
                record["qualification"] == originals[module]["qualification"] and
                record["raw_verification_completed"] is False and
                record["new_compile"] is False and record["proof_replay"] is False,
                "complete selected historical original binding")
        selected.append(record)
    require(not set(RECENT_INSTALL_MODULES).intersection(dict(SUBJECTS)),
            "historical success must not be compiled")
    return {"schema": "p196-persistent-column304-selected-recent-originals-v1",
            "status": "EXACT_7_ORIGINALS_SELECTED_RAW_VERIFICATION_PENDING",
            "selected_modules": RECENT_INSTALL_MODULES, "objects": selected,
            "historical_originals_authenticated": 65, "original_costs_unchanged": True,
            "local_qualifications_preserved": True, "raw_verification_completed": False,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}


def authenticate_native195_originals(manifest, basis, api, metadata):
    require(api["schema"] == "p196-persistent-column304-native195-originals-api-v1" and
            api["status"] == "FROZEN_106_OFFICIAL_ORIGINALS_ONLY_NO_RECOMPILE",
            "original195 API identity")
    require(api["selected_modules"] == NATIVE195_SELECTED_MODULES and
            manifest["selected_native195_modules"] == NATIVE195_SELECTED_MODULES and
            manifest["native195_originals"] == api["original_objects"] and
            manifest["prior_native195_verification"] == api["prior_verification"],
            "exact106 original195 rows and full history")
    require(api["original_restoration"] == NATIVE195_RESTORATION_BASIS and
            set(metadata) == set(api["metadata_bindings"]),
            "complete immutable original195 metadata basis")
    require(api["run_id"] == 51993351261 and api["run_attempt"] == 1 and
            api["job_id"] == 160756490426 and
            api["head_sha"] == "8d764c57f6cb71fe1fd7edf349f2c9ecc3837726",
            "exact original195 run identity")
    require(api["original_result"] == api["metadata_bindings"][api["result_file"]] and
            api["original_authentication"] == api["metadata_bindings"][api["authentication_file"]],
            "original result and authentication pin bindings")
    result = metadata[api["result_file"]]
    authentication = metadata[api["authentication_file"]]
    require(authentication["schema"] == "p196-native195-original-intake-authentication-v1" and
            authentication["terminal_original_job"] is True and
            authentication["run_id"] == api["run_id"] and
            authentication["run_attempt"] == api["run_attempt"] and
            authentication["job_id"] == api["job_id"] and
            authentication["head_sha"] == api["head_sha"] and
            authentication["original_result"] == api["original_result"],
            "original terminal intake authentication")
    require(result["schema"] == "p196-five-roots-next-column-source-verification-result-v1" and
            result["status"] == api["original_status"] and
            result["official_subjects"] == 195 and
            result["canonical_acceptance"] is False and result["ledger_changed"] is False and
            result["old_source_compiles"] == 0 and result["old_proof_replays"] == 0,
            "original195 result and qualification")
    require(result["activation"]["commit"] == api["head_sha"] and
            str(result["activation"]["run_id"]) == str(api["run_id"]) and
            result["activation"]["run_attempt"] == api["run_attempt"],
            "original result activation identity")
    previous = {r["module"]: r for r in basis["subjects"]}
    rows = {r["module"]: r for r in result["subjects"]}
    require(len(previous) == len(basis["subjects"]) == len(rows) == len(result["subjects"]) == 195 and
            [r["module"] for r in result["subjects"]] == [r["module"] for r in basis["subjects"]],
            "complete ordered original195 subject identities")
    for original in result["subjects"]:
        expected = previous[original["module"]]
        require(original["source_git_blob"] == expected["source"]["git_blob"] and
                original["prior_status"] == expected["prior_status"],
                "all original source and earlier outcome histories")
    expected_unknown = {r["module"]: "UNKNOWN" for r in basis["subjects"]
                        if r["prior_status"] == "UNKNOWN"}
    require(result["original_native103_outcomes"] == expected_unknown,
            "both earlier UNKNOWN outcomes remain preserved")
    originals = {r["module"]: r for r in manifest["original_objects"]}
    selected = {r["module"]: r for r in api["original_objects"]}
    require(len(api["original_objects"]) == len(selected) == 106 and
            sorted(selected) == NATIVE195_SELECTED_MODULES and
            all(originals.get(module) == row for module, row in selected.items()),
            "exact unique106 original195 restoration rows")
    require(not set(selected).intersection(dict(SUBJECTS)),
            "successful original195 source must never be compiled")
    custody = api["custody"]
    require(re.fullmatch(r"[0-9a-f]{40}", custody["commit"]) is not None,
            "immutable original195 custody commit")
    prefix = safe_name(custody["prefix"])
    records = []
    for module in NATIVE195_SELECTED_MODULES:
        row, original, source = selected[module], rows[module], previous[module]
        require(original["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
                original["source"] == source["source"] == row["source"] and
                original["object"] == original["retained_original_object"] == row["object"] and
                original["execution"] == row["original_execution"] and
                original["axioms"] == row["printed_axioms"] and
                original["prior_status"] == row["prior_status"] and
                original["source_changed"] == row["original_source_changed"],
                "complete selected original source object process audit and history")
        process = row["original_execution"]
        require(process["returncode"] == 0 and process["termination"] is None and
                process["wall_limit_seconds"] == 1200 and
                process["address_space_limit_bytes"] == 6442450944,
                "original successful bounded process")
        require(len(row["printed_axioms"]) == len(source["axiom_commands"]),
                "original source print count")
        for audit, command in zip(row["printed_axioms"], source["axiom_commands"]):
            require((audit["declaration"] == command or
                     audit["declaration"].endswith("." + command)) and
                    set(audit["axioms"]) <= ALLOWED_AXIOMS,
                    "original source-bound printed declaration and permitted axioms")
        transport = row["transport"]
        require(transport["kind"] == "gzip" and
                transport["retained_commit"] == custody["commit"] and
                safe_name(transport["retained_path"]).startswith(prefix + "/") and
                0 < row["object"]["bytes"] <= 67108864,
                "exact bounded original195 compressed transport")
        require(row["new_compile_requested"] is False and
                row["proof_replay_requested"] is False and
                isinstance(row["qualification"], str) and row["qualification"],
                "original-only restoration with preserved qualification")
        records.append({"module": module, "source": row["source"], "object": row["object"],
            "original_execution": process, "printed_axioms": row["printed_axioms"],
            "original_status": original["status"], "prior_status": original["prior_status"],
            "original_source_changed": original["source_changed"],
            "qualification": row["qualification"], "transport": transport,
            "raw_verification_completed": False, "new_compile": False, "proof_replay": False})
    return {"schema": "p196-persistent-column304-native195-original-authentication-v1",
            "status": "EXACT_106_OFFICIAL_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
            "selected_modules": NATIVE195_SELECTED_MODULES, "objects": records,
            "original_batch_status": result["status"], "original_costs_unchanged": True,
            "earlier_unknown_histories_preserved": True, "raw_verification_completed": False,
            "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}


def download_toolchain(spec, work, output, token):
    require(spec["tag"] == "v4.19.0" and spec["asset_id"] == 250981932 and
            spec["asset_bytes"] == 343842845, "official toolchain identity")
    metadata = api_json("https://api.github.com/repos/leanprover/lean4/releases/assets/250981932",
                        1024 * 1024, token)
    require(metadata["id"] == spec["asset_id"] and metadata["size"] == spec["asset_bytes"] and
            metadata["name"] == "lean-4.19.0-linux.tar.zst", "official release asset metadata")
    url = "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst"
    require(metadata["browser_download_url"] == url, "official release URL")
    archive = work / "official-lean-4.19.0.tar.zst"
    total, sha = 0, hashlib.sha256()
    request = urllib.request.Request(url, headers={"User-Agent": "p196-cp114-six-source"})
    begin = time.monotonic()
    with urllib.request.build_opener(ReleaseRedirect()).open(request, timeout=60) as response:
        require(response.status == 200, "release download status")
        with archive.open("xb") as stream:
            while block := response.read(1024 * 1024):
                total += len(block)
                require(total <= spec["asset_bytes"] and time.monotonic()-begin <= 900,
                        "release download bound")
                sha.update(block)
                stream.write(block)
    require(total == spec["asset_bytes"], "release archive size")
    record = {"asset_id": metadata["id"], "url": url, "bytes": total,
              "observed_archive_sha256": sha.hexdigest(),
              "upstream_asset_digest": metadata.get("digest"),
              "authentication": "official GitHub immutable asset ID and HTTPS release transport",
              "historical_research_dependencies_reauthenticated_as_compiled": False}
    tar_path = work / "official-lean.tar"
    decompression = run_process(["zstd", "-d", "--no-progress", "-o", str(tar_path), str(archive)],
        work, dict(os.environ), output / "toolchain-zstd.stdout.txt",
        output / "toolchain-zstd.stderr.txt", 300, 2147483648, 4294967296)
    require(decompression["returncode"] == 0 and decompression["termination"] is None,
            "toolchain decompression")
    require(tar_path.stat().st_size <= 4294967296, "toolchain tar bound")
    destination = work / "toolchain"
    destination.mkdir()
    count = unpacked = 0
    with tarfile.open(tar_path, "r|") as archive_stream:
        for member in archive_stream:
            name = safe_name(member.name)
            require(name == "lean-4.19.0-linux" or name.startswith("lean-4.19.0-linux/"),
                    "toolchain root")
            count += 1
            unpacked += member.size
            require(count <= 100000 and unpacked <= 4294967296, "toolchain unpack bounds")
            archive_stream.extract(member, path=destination, filter="data")
    lean = destination / "lean-4.19.0-linux/bin/lean"
    require(lean.is_file() and (destination / "lean-4.19.0-linux/lib/lean/Std.olean").is_file(),
            "official compiler and Std")
    version = run_process([str(lean), "--version"], work, dict(os.environ),
        output / "lean-version.stdout.txt", output / "lean-version.stderr.txt",
        30, 2147483648, 67108864)
    require(version["returncode"] == 0 and version["termination"] is None, "Lean version command")
    version_text = (output / "lean-version.stdout.txt").read_text()
    require(re.search(r"\bversion 4\.19\.0\b", version_text) is not None, "Lean 4.19.0 version")
    record.update(executable=pin_file(lean), version=version_text, version_process=version,
                  decompression=decompression, unpacked_members=count, unpacked_bytes=unpacked)
    atomic_json(output / "TOOLCHAIN.json", record)
    archive.unlink()
    tar_path.unlink()
    return lean, record

def copy_original(data, destination, expected):
    require(not destination.exists() and not destination.is_symlink(), "original output already exists")
    verify_bytes(data, expected, "restored import")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as stream:
        stream.write(data)
    destination.chmod(0o444)

def read_foundation_tar(path, cache_files, selected, library, maximum_members, maximum_bytes, deadline=None):
    selected_map = {x["inner_path"]: x for x in selected}
    require(len(selected_map) == len(selected), "duplicate selected archive paths")
    seen_files, selected_seen, seen_names = set(), set(), set()
    declared_bytes = 0
    count = 0
    with tarfile.open(path, "r|") as stream:
        for member in stream:
            count += 1
            require(count <= maximum_members, "inner member count")
            require(deadline is None or time.monotonic() <= deadline, "original restoration wall limit")
            if member.isdir() and member.name in (".", "./"):
                require("." not in seen_names, "duplicate inner root directory")
                seen_names.add(".")
                continue
            name = safe_name(member.name)
            require(name not in seen_names, "duplicate inner member")
            seen_names.add(name)
            if member.isdir():
                continue
            require(member.isfile() and name in cache_files, "unexpected inner file or link")
            meta = cache_files[name]
            require(meta["archive_type"] == "regular" and member.size == meta["bytes"],
                    "inner file metadata")
            declared_bytes += member.size
            require(declared_bytes <= maximum_bytes, "inner declared byte limit")
            seen_files.add(name)
            if name in selected_map:
                row = selected_map[name]
                require(member.size == row["object"]["bytes"] and
                        meta["sha256"] == row["object"]["sha256"], "selected archive pin")
                handle = stream.extractfile(member)
                require(handle is not None, "selected member reader")
                data = handle.read(row["object"]["bytes"] + 1)
                require(handle.read(1) == b"", "selected member trailing bytes")
                copy_original(data, library / module_file(row["module"], ".olean"), row["object"])
                selected_seen.add(name)
    require(seen_files == set(cache_files), "complete inner file-name inventory")
    require(selected_seen == set(selected_map), "complete selected original restoration")
    return {"all_regular_members": len(seen_files), "selected_object_files": len(selected_seen),
            "declared_regular_bytes": declared_bytes, "inner_members_seen": count,
            "unselected_payload_hashes_computed": 0}

def restore_foundation(bundle, work, output, library, token, deadline):
    archives = strict_json(git_blob(bundle["archives_manifest"], token))
    cache = strict_json(git_blob(bundle["cache_files_manifest"], token))
    locator = strict_json(git_blob(bundle["root_locator"], token))
    archive = bundle["archive"]
    progress = {"status": "READING_COMMITTED_PARTS", "verified_parts": 0, "inner_stream_started": False,
                "original_actions_artifact_downloads": 0}
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    require([x for x in archives["archives"] if x["name"] == "closure"] == [archive],
            "retained archive descriptor")
    require(locator["retention_commit"] == bundle["retained_commit"] and
            locator["inner"] == bundle["inner"], "root retained-bundle locator")
    require(len(cache["files"]) == bundle["cache_regular_members"] == 1338 and
            sum(x["bytes"] for x in cache["files"].values()) == bundle["cache_regular_bytes"],
            "original cache-file inventory")
    require(len(archive["parts"]) == 167 and archive["zip_members"] == 281,
            "fixed retained archive counts")
    outer = work / "retained-native34-closure.zip"
    digest = hashlib.sha256()
    size = 0
    with outer.open("xb") as combined:
        for index, part in enumerate(archive["parts"]):
            require(time.monotonic() <= deadline, "original restoration wall limit")
            require(part["index"] == index, "retained part order")
            data = git_blob(part, token)
            combined.write(data)
            digest.update(data)
            size += len(data)
            progress.update(verified_parts=index+1, verified_part_bytes=size)
            atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    require(size == archive["zip_bytes"] and digest.hexdigest() == archive["zip_sha256"],
            "retained whole ZIP identity")
    inner = work / "foundation-lake.tar.zst"
    with zipfile.ZipFile(outer) as zipped:
        infos = zipped.infolist()
        require(len(infos) == 281, "outer member count")
        names = [safe_name(x.filename) for x in infos]
        require(len(set(names)) == len(names), "duplicate outer member")
        require(sum(x.file_size for x in infos) <= 536870912, "outer expanded size limit")
        for info in infos:
            require(not (info.flag_bits & 1), "encrypted member refused")
            require(stat.S_IFMT(info.external_attr >> 16) != stat.S_IFLNK, "outer symlink")
        info = zipped.getinfo(bundle["inner"]["path"])
        require(info.file_size == bundle["inner"]["bytes"], "inner container size")
        with zipped.open(info) as stream, inner.open("xb") as target:
            remaining = bundle["inner"]["bytes"]
            while remaining:
                block = stream.read(min(1024 * 1024, remaining))
                require(block, "truncated inner container")
                target.write(block)
                remaining -= len(block)
            require(stream.read(1) == b"", "inner trailing bytes")
    inner_pin = pin_file(inner)
    require(all(inner_pin[k] == bundle["inner"][k] for k in ("bytes", "sha256")),
            "inner container hash")
    tar_path = work / "foundation-lake.tar"
    process = run_process(["zstd", "-d", "--no-progress", "-o", str(tar_path), str(inner)],
        work, dict(os.environ), output / "foundation-zstd.stdout.txt",
        output / "foundation-zstd.stderr.txt", 300, 2147483648, 536870912)
    require(process["returncode"] == 0 and process["termination"] is None, "foundation decompression")
    require(tar_path.stat().st_size <= 536870912, "inner tar size limit")
    progress.update(status="READING_EXACT_INNER_ONCE", inner_stream_started=True)
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    inventory = read_foundation_tar(tar_path, cache["files"], bundle["selected"], library, 4096, 536870912, deadline)
    require(inventory["selected_object_files"] == 104 and
            inventory["declared_regular_bytes"] == bundle["cache_regular_bytes"],
            "foundation restoration totals")
    receipt = {"retained_commit": bundle["retained_commit"], "original_run_id": bundle["original_run_id"],
        "archive_sha256": archive["zip_sha256"], "archive_bytes": size, "inner": inner_pin,
        "inspection": inventory, "decompression": process, "selected": bundle["selected"],
        "original_actions_artifact_downloads": 0, "new_scoped_inner_streams": 1,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "ledger_read_or_installed": False, "old_acceptance_reclassified": False}
    atomic_json(output / "FOUNDATION_RESTORATION.json", receipt)
    progress.update(status="EXACT_104_ORIGINALS_RESTORED", selected_objects=104)
    atomic_json(output / "FOUNDATION_PROGRESS.json", progress)
    outer.unlink()
    inner.unlink()
    tar_path.unlink()
    return receipt

def audit_axioms(text, module, commands):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         re.MULTILINE)
    records = []
    for match in pattern.finditer(text):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, "unapproved axiom")
        records.append({"declaration": match.group(1), "axioms": axioms})
    require(len(records) == len(commands), "axiom-print count")
    namespace = module.removeprefix("P196.")
    for record, command in zip(records, commands):
        expected = command if command.startswith((namespace + ".", "W20ScalarT240.")) else namespace + "." + command
        name = record["declaration"]
        require(name == expected or name.endswith("." + expected), "axiom declaration identity")
    return records

def original_envelope(data, module, source, process):
    compressed = gzip.compress(data, mtime=0)
    return {"schema": "p196-cp114-original-official-object-v1", "module": module,
        "source": source, "original_object": pin_bytes(data), "encoding": "gzip+base64",
        "compressed_bytes": len(compressed), "compressed_sha256": hashlib.sha256(compressed).hexdigest(),
        "data": base64.b64encode(compressed).decode(), "execution": process,
        "old_object_recompiled": False, "canonical_acceptance": False,
        "inherited_research_distribution_qualification_preserved": True}

def terminate(signum, frame):
    for pid in tuple(ACTIVE):
        kill_group(pid)
    raise RuntimeError("controller interrupted by signal " + str(signum))

def emit_retained_text(kind, module, path, byte_limit):
    require(kind in ("stdout", "stderr", "original_object_envelope"), "retained text kind")
    require(MODULE_RE.fullmatch(module) is not None, "retained text module")
    require(byte_limit in (2 * 1024 * 1024, 8 * 1024 * 1024), "retained text fixed limit")
    require(path.is_file() and not path.is_symlink(), "retained text regular file")
    size = path.stat().st_size
    if size > byte_limit:
        return {"kind": kind, "module": module, "status": "COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY",
                "bytes": size, "log_byte_limit": byte_limit, "log_emitted": False}
    data = path.read_bytes()
    require(len(data) == size and len(data) <= byte_limit, "retained text stable bounded bytes")
    whole = pin_bytes(data)
    count = max(1, (len(data) + 262143) // 262144)
    header = {"schema": "p196-persistent-column304-retained-text-parts-v1", "kind": kind, "module": module,
              "whole": whole, "parts": count, "part_byte_limit": 262144}
    def emit(marker, value):
        raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        print(marker + base64.b64encode(raw).decode(), flush=True)
    emit("P196_PERSISTENT_COLUMN304_RETAINED_BEGIN_BASE64=", header)
    parts = []
    for index in range(count):
        chunk = data[index * 262144:(index + 1) * 262144]
        part = {"index": index, **pin_bytes(chunk)}
        emit("P196_PERSISTENT_COLUMN304_RETAINED_PART_BASE64=",
             {**header, "part": part, "content_base64": base64.b64encode(chunk).decode()})
        parts.append(part)
    complete = {**header, "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "part_pins": parts, "log_emitted": True}
    emit("P196_PERSISTENT_COLUMN304_RETAINED_END_BASE64=", complete)
    return complete

def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-persistent-column304-source-evidence"
    require(not output.exists(), "existing run output refused")
    output.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]) / "p196-persistent-column304-source-work"
    result = {"schema": "p196-persistent-column304-source-verification-result-v1", "status": "SETUP_STARTED",
        "original_labeled_local_outcome": "UNKNOWN", "official_subjects": 304,
        "original_native103_outcomes": {module: "UNKNOWN" for module in UNKNOWN_NATIVE103_SUBJECTS},
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "canonical_acceptance": False, "ledger_changed": False,
        "subjects": [{"module": m, "source_git_blob": s, "status": "NOT_INVOKED",
                      "prior_status": SUBJECT_PRIOR_STATUS[m]} for m, s in SUBJECTS]}
    signal.signal(signal.SIGTERM, terminate)
    signal.signal(signal.SIGINT, terminate)
    atomic_json(output / "RESULT.json", result)
    exit_code = 2
    try:
        require(not work.exists(), "existing work directory refused")
        work.mkdir()
        gate = root / GATE / "gate"
        config_raw = (gate / "INPUTS.json").read_bytes()
        cfg = strict_json(config_raw)
        result["activation"] = validate_activation(config_raw, cfg, root)
        require(cfg["schema"] == "p196-persistent-column304-source-verification-inputs-v1", "configuration schema")
        require(cfg["source_checkpoint"] == "1a44874f22bbe4e1dcaca752925292fd50fbadaa",
                "source checkpoint")
        verify_bytes(Path(__file__).read_bytes(), cfg["controller"], "controller")
        verify_bytes((gate / "tests.py").read_bytes(), cfg["tests"], "controller fixtures")
        raw = (gate / "RESTORATION.json").read_bytes()
        verify_bytes(raw, cfg["restoration"], "restoration manifest")
        manifest = strict_json(raw)
        restored_modules = validate_scope(manifest)
        require(cfg["scope"] == manifest["scope"], "configuration and restoration scope")
        require(shutil.which("zstd") is not None and sys.version_info >= (3, 12),
                "Python3.12 and zstd prerequisites")
        (output / "INPUTS.original.json").write_bytes(config_raw)
        (output / "RESTORATION.original.json").write_bytes(raw)
        token = os.environ.get("GH_TOKEN", "")
        require(token, "read-only repository token missing")
        basis_raw = (gate / "OFFICIAL_AUTHENTICATION_BASIS.json").read_bytes()
        verify_bytes(basis_raw, OFFICIAL_AUTHENTICATION_BASIS, "official authentication basis")
        basis = strict_json(basis_raw)
        (output / "OFFICIAL_AUTHENTICATION_BASIS.original.json").write_bytes(basis_raw)
        prior_result_raw = git_blob(PRIOR_OFFICIAL_RESULT, token)
        prior_auth_raw = git_blob(PRIOR_OFFICIAL_AUTHENTICATION, token)
        earlier_manifest = dict(basis)
        earlier_manifest["prior_official"] = basis["prior_official"]["previous_prior_official"]
        earlier_reuse = authenticate_reused_official(
            earlier_manifest, strict_json(prior_result_raw), strict_json(prior_auth_raw))
        current_result_raw = git_blob(CURRENT_OFFICIAL_RESULT, token)
        current_auth_raw = git_blob(CURRENT_OFFICIAL_AUTHENTICATION, token)
        result["authenticated_prior_official_originals"] = authenticate_current_official(
            basis, strict_json(current_result_raw), strict_json(current_auth_raw), earlier_reuse)
        result["reused_official_originals"] = select_official_originals(
            manifest, basis, result["authenticated_prior_official_originals"])
        (output / "PRIOR_OFFICIAL_RESULT.json").write_bytes(prior_result_raw)
        (output / "PRIOR_OFFICIAL_AUTHENTICATION.json").write_bytes(prior_auth_raw)
        (output / "CURRENT_OFFICIAL_RESULT.json").write_bytes(current_result_raw)
        (output / "CURRENT_OFFICIAL_AUTHENTICATION.json").write_bytes(current_auth_raw)
        atomic_json(output / "OFFICIAL_ORIGINAL_REUSE.json", result["reused_official_originals"])
        atomic_json(output / "HISTORICAL_FOUR_ORIGINAL_AUTHENTICATION.json",
                    result["authenticated_prior_official_originals"])
        std2_metadata = {}
        for filename, expected in STD2_METADATA_PINS.items():
            std2_raw = (gate / filename).read_bytes()
            verify_bytes(std2_raw, expected, "original Std2 metadata " + filename)
            std2_metadata[filename] = strict_json(std2_raw)
            (output / filename).write_bytes(std2_raw)
        result["authenticated_std2_original"] = authenticate_std2_original(manifest, std2_metadata)
        atomic_json(output / "STD2_ORIGINAL_AUTHENTICATION.json", result["authenticated_std2_original"])
        require(cfg["recent_originals_api"] == RECENT_API_PIN, "recent API configuration binding")
        recent_api_raw = (gate / "RECENT_ORIGINALS_API.json").read_bytes()
        verify_bytes(recent_api_raw, RECENT_API_PIN, "recent original API")
        recent_api = strict_json(recent_api_raw)
        (output / "RECENT_ORIGINALS_API.json").write_bytes(recent_api_raw)
        recent_metadata = {}
        for filename, expected in recent_api["metadata_bindings"].items():
            require(re.fullmatch(r"[A-Z][A-Z0-9_]*\.json", filename) is not None,
                    "staged recent-original JSON basename")
            metadata_raw = (gate / filename).read_bytes()
            verify_bytes(metadata_raw, expected, "recent original metadata " + filename)
            recent_metadata[filename] = strict_json(metadata_raw)
            (output / filename).write_bytes(metadata_raw)
        require(cfg["native195_restoration_basis"] == NATIVE195_RESTORATION_BASIS,
                "original195 restoration basis configuration")
        native195_basis_raw = (gate / "NATIVE195_RESTORATION_BASIS.json").read_bytes()
        verify_bytes(native195_basis_raw, NATIVE195_RESTORATION_BASIS, "original195 immutable basis")
        native195_basis = strict_json(native195_basis_raw)
        (output / "NATIVE195_RESTORATION_BASIS.json").write_bytes(native195_basis_raw)
        result["historical_recent_original_authentication"] = authenticate_recent_originals(
            native195_basis, recent_api, recent_metadata)
        result["authenticated_recent_originals"] = select_recent_originals(
            manifest, native195_basis, result["historical_recent_original_authentication"])
        atomic_json(output / "HISTORICAL_RECENT_ORIGINAL_AUTHENTICATION.json",
                    result["historical_recent_original_authentication"])
        atomic_json(output / "RECENT_ORIGINAL_AUTHENTICATION.json",
                    result["authenticated_recent_originals"])
        require(isinstance(NATIVE195_API_PIN, dict) and
                cfg["native195_originals_api"] == NATIVE195_API_PIN,
                "final original195 API configuration")
        native195_api_raw = (gate / "NATIVE195_ORIGINALS_API.json").read_bytes()
        verify_bytes(native195_api_raw, NATIVE195_API_PIN, "original195 API")
        native195_api = strict_json(native195_api_raw)
        (output / "NATIVE195_ORIGINALS_API.json").write_bytes(native195_api_raw)
        native195_metadata = {}
        for filename, expected in native195_api["metadata_bindings"].items():
            require(re.fullmatch(r"[A-Z][A-Z0-9_]*\.json", filename) is not None,
                    "staged original195 JSON basename")
            metadata_raw = (gate / filename).read_bytes()
            verify_bytes(metadata_raw, expected, "original195 metadata " + filename)
            native195_metadata[filename] = strict_json(metadata_raw)
            (output / filename).write_bytes(metadata_raw)
        result["authenticated_native195_originals"] = authenticate_native195_originals(
            manifest, native195_basis, native195_api, native195_metadata)
        atomic_json(output / "NATIVE195_ORIGINAL_AUTHENTICATION.json",
                    result["authenticated_native195_originals"])
        source_root, old_library, new_library = work / "src", work / "original-lib", work / "new-lib"
        source_root.mkdir()
        old_library.mkdir()
        new_library.mkdir()
        for subject in manifest["subjects"]:
            data = (root / GATE / subject["stored_source"]).read_bytes()
            verify_bytes(data, subject["source"], "selected source")
            destination = source_root / module_file(subject["module"], ".lean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            evidence_source = output / "sources" / (subject["module"] + ".lean.txt")
            evidence_source.parent.mkdir(parents=True, exist_ok=True)
            evidence_source.write_bytes(data)
        for review in manifest["source_reviews"]:
            data = git_blob(review, token)
            path = output / "source-reviews" / (review["git_blob"] + ".json")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        result["status"] = "RESTORING_ORIGINAL_IMPORTS"
        atomic_json(output / "RESULT.json", result)
        restore_started = time.monotonic()
        result["foundation"] = restore_foundation(manifest["foundation_bundle"], work, output,
                                                  old_library, token, restore_started + 1800)
        original_records = []
        installed_std2 = []
        installed_recent = []
        installed_native195 = []
        for row in manifest["original_objects"]:
            require(time.monotonic()-restore_started <= 1800, "original restoration wall limit")
            data = git_blob(row["transport"]["pin"], token)
            original = decode_object(row["transport"], data, row["module"], row["object"], row["source"])
            copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])
            if row["module"] == STD2_MODULE:
                installed_std2.append({"module": STD2_MODULE, "source": row["source"],
                    "object": row["object"], "transport": row["transport"]["pin"],
                    "status": "BOUNDED_GZIP_AND_RAW_IDENTITIES_VERIFIED_THEN_INSTALLED",
                    "raw_decode_completed": True, "raw_object_installed": True,
                    "new_compile": False, "proof_replay": False})
                atomic_json(output / "STD2_ORIGINAL_INSTALLATION.json",
                    {"schema": "p196-clock-boundary-seven-std2-original-installation-v1",
                     "installed": installed_std2, "original_costs_unchanged": True,
                     "canonical_acceptance": False})
            if row["module"] in RECENT_INSTALL_MODULES:
                installed_recent.append({"module": row["module"], "source": row["source"],
                    "object": row["object"], "transport": row["transport"]["pin"],
                    "qualification": row["qualification"],
                    "status": "EXACT_TRANSPORT_AND_BOUNDED_RAW_IDENTITIES_VERIFIED_THEN_INSTALLED",
                    "raw_verification_completed": True, "new_compile": False, "proof_replay": False})
                atomic_json(output / "RECENT_ORIGINAL_INSTALLATION.json",
                    {"schema": "p196-persistent-column304-recent-original-installation-v1",
                     "installed": installed_recent, "original_costs_unchanged": True,
                     "local_qualifications_preserved": True, "canonical_acceptance": False})
            if row["module"] in NATIVE195_SELECTED_MODULES:
                installed_native195.append({"module": row["module"], "source": row["source"],
                    "object": row["object"], "transport": row["transport"]["pin"],
                    "qualification": row["qualification"],
                    "status": "EXACT_TRANSPORT_AND_BOUNDED_RAW_IDENTITIES_VERIFIED_THEN_INSTALLED",
                    "raw_verification_completed": True, "new_compile": False, "proof_replay": False})
                atomic_json(output / "NATIVE195_ORIGINAL_INSTALLATION.json",
                    {"schema": "p196-persistent-column304-native195-original-installation-v1",
                     "installed": installed_native195, "original_costs_unchanged": True,
                     "earlier_unknown_histories_preserved": True, "canonical_acceptance": False})
            original_records.append({"module": row["module"], "source": row["source"],
                "object": row["object"], "transport": row["transport"]["pin"],
                "qualification": row["qualification"], "new_compile": False})
            atomic_json(output / "RESEARCH_RESTORATION.json",
                        {"status": "IN_PROGRESS", "restored": original_records})
        require([r["module"] for r in installed_std2] == [STD2_MODULE],
                "exactly one Std2 bounded raw verification and installation")
        result["raw_verified_std2_originals"] = installed_std2
        require(sorted(row["module"] for row in installed_recent) == RECENT_INSTALL_MODULES,
                "exact7 recent original raw verifications and installations")
        result["raw_verified_recent_originals"] = installed_recent
        require(sorted(row["module"] for row in installed_native195) == NATIVE195_SELECTED_MODULES,
                "exact106 original195 raw verifications and installations")
        result["raw_verified_native195_originals"] = installed_native195
        actual_files = {p.relative_to(old_library).as_posix() for p in old_library.rglob("*") if p.is_file()}
        require(actual_files == {module_file(m, ".olean").as_posix() for m in restored_modules},
                "exact257 restored import files")
        for path in old_library.rglob("*"):
            if path.is_dir():
                path.chmod(0o555)
        old_library.chmod(0o555)
        atomic_json(output / "RESEARCH_RESTORATION.json",
                    {"status": "EXACT_153_ORIGINALS_RESTORED", "restored": original_records,
                     "source_compiles": 0, "proof_replays": 0, "canonical_acceptance": False})
        result["restored_original_count"] = 257
        result["restored_prior_official_success_count"] = 2
        result["restored_std2_success_count"] = 1
        result["restored_recent_success_count"] = 7
        result["restored_native195_success_count"] = 106
        import_library = work / "import-lib"
        result["shared_import_root"] = prepare_shared_import_root(
            old_library, new_library, import_library, restored_modules, set(dict(SUBJECTS)))
        atomic_json(output / "IMPORT_ROOT.json", result["shared_import_root"])
        lean, toolchain = download_toolchain(cfg["toolchain"], work, output, token)
        result["toolchain"] = toolchain
        result["status"] = "VERIFYING_304_PERSISTENT_COLUMN_SUBJECTS"
        atomic_json(output / "RESULT.json", result)
        env = dict(os.environ)
        env.pop("GH_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        env["LEAN_PATH"] = str(import_library)
        passed = set()
        subject_names = set(dict(SUBJECTS))
        for index, subject in enumerate(manifest["subjects"]):
            row = result["subjects"][index]
            module = subject["module"]
            prerequisites = subject_names.intersection(manifest["imports"][module])
            if not prerequisites <= passed:
                row.update(status="BLOCKED_BY_FAILED_SUBJECT", unmet_dependencies=sorted(prerequisites-passed))
                atomic_json(output / "RESULT.json", result)
                continue
            relative = module_file(module, ".lean")
            source = source_root / relative
            require(not (new_library / module_file(module, ".olean")).exists(), "subject object already exists")
            object_path = new_library / module_file(module, ".olean")
            object_path.parent.mkdir(parents=True, exist_ok=True)
            verify_bytes(source.read_bytes(), subject["source"], "pre-invocation source")
            directory = output / "subjects" / module
            directory.mkdir(parents=True)
            row.update(status="OFFICIAL_INVOCATION_STARTED", source=subject["source"],
                       prior_status=subject["prior_status"],
                       source_changed=(subject["source"]["git_blob"] != PREVIOUS_SOURCE_PINS[module]))
            atomic_json(output / "RESULT.json", result)
            atomic_json(directory / "STARTED.json", row)
            process = run_process([str(lean), "-j1", "-o", str(object_path), relative.as_posix()],
                source_root, env, directory / "STDOUT.txt", directory / "STDERR.txt",
                1200, 6442450944, 67108864, 33554432)
            row["execution"] = process
            atomic_json(directory / "PROCESS.json", process)
            atomic_json(output / "RESULT.json", result)
            verify_bytes(source.read_bytes(), subject["source"], "post-invocation source")
            if process["returncode"] != 0 or process["termination"] is not None:
                row["status"] = "OFFICIAL_COMPILE_FAILED"
                if object_path.exists():
                    row["partial_object"] = pin_file(object_path)
                    shutil.copyfile(object_path, directory / "PARTIAL_UNACCEPTED.olean.bin")
                    object_path.unlink()
            else:
                require(object_path.is_file(), "successful compiler output missing")
                data = object_path.read_bytes()
                require(len(data) <= 67108864, "subject object size limit")
                row["object"] = pin_bytes(data)
                retained_object = directory / "ORIGINAL.olean.bin"
                shutil.copyfile(object_path, retained_object)
                require(pin_file(retained_object) == row["object"], "retained original object copy")
                retained_object.chmod(0o444)
                row["retained_original_object"] = row["object"]
                try:
                    audit = audit_axioms((directory / "STDOUT.txt").read_text(),
                                         module, subject["axiom_commands"])
                    object_path.chmod(0o444)
                    row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS", axioms=audit)
                    passed.add(module)
                except BaseException as error:
                    if isinstance(error, (KeyboardInterrupt, SystemExit)) or (
                            isinstance(error, RuntimeError) and
                            str(error).startswith("controller interrupted by signal ")):
                        raise
                    passed.discard(module)
                    row.update(status="OFFICIAL_AXIOM_OUTPUT_REJECTED", audit_error=str(error))
                    object_path.unlink()
                atomic_json(directory / "ORIGINAL_OBJECT.json",
                            original_envelope(data, module, subject["source"], process))
            row["retained_log_copies"] = [
                emit_retained_text("stdout", module, directory / "STDOUT.txt", 2 * 1024 * 1024),
                emit_retained_text("stderr", module, directory / "STDERR.txt", 2 * 1024 * 1024)]
            if (directory / "ORIGINAL_OBJECT.json").is_file():
                row["retained_log_copies"].append(emit_retained_text(
                    "original_object_envelope", module, directory / "ORIGINAL_OBJECT.json",
                    8 * 1024 * 1024))
            atomic_json(directory / "EXECUTION.json", row)
            atomic_json(output / "RESULT.json", result)
        result["status"] = "PERSISTENT_COLUMN_304_SOURCE_OFFICIAL_VERIFICATION_PASS" if len(passed) == 304 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        result["verified_original_cohort"] = sorted(passed | set(SELECTED_OFFICIAL_MODULES) | {STD2_MODULE} | set(RECENT_INSTALL_MODULES) | set(NATIVE195_SELECTED_MODULES))
        result["native_invocations"] = sum("execution" in row for row in result["subjects"])
        exit_code = 0 if len(passed) == 304 else 1
    except BaseException as error:
        result["status"] = "STOPPED_WITH_PRESERVED_EVIDENCE"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        (output / "CONTROLLER_TRACEBACK.txt").write_text(traceback.format_exc())
    finally:
        for pid in tuple(ACTIVE):
            kill_group(pid)
        result["completed_process_records"] = sum("execution" in row for row in result["subjects"])
        result["native_invocations"] = result["completed_process_records"]
        result["started_without_final_process_record"] = [
            row["module"] for row in result["subjects"]
            if row["status"] == "OFFICIAL_INVOCATION_STARTED" and "execution" not in row]
        result["native_invocations_count_is_lower_bound"] = bool(result["started_without_final_process_record"])
        result["controller_elapsed_seconds"] = time.monotonic()-START
        result["github_metadata_or_retained_blob_requests"] = len(HTTP_CALLS)
        result["original_actions_artifact_downloads"] = 0
        result["permanent_intake_owner"] = "runtime_setup; one original outcome intake after this job"
        atomic_json(output / "HTTP_READS.json", HTTP_CALLS)
        atomic_json(output / "RESULT.json", result)
        encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
        require(len(encoded) <= 2 * 1024 * 1024, "result envelope limit")
        print("P196_PERSISTENT_COLUMN304_SOURCE_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
