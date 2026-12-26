#!/usr/bin/env python3
"""Exact frozen 218-source verification with immutable original imports."""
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
BRANCH = "ci/494839-z4579-phase27-source-verification"
WORKFLOW = ".github/workflows/p196_z4579_phase27_source_verification.yml"
GATE = "research/checkpoints/494839-z4579-phase27-source-verification"
SUBJECTS = (
    ("P196.W20ScalarT240.Terminal20TwelfthFourBoundary", "b9185152293dfce0aa06648a3e860d9b69b61dae"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortLevels", "799fa9df0171b87137bb1a363adc42e7be8222a0"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep21", "b1354695dbd02070186bad9bd649ade7d205d83f"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep22", "6db5e6c4ec62f0cb195f8e15250b5c571debbf8c"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep23", "113a8074a8e54eba0f6c72281dae43fa27503856"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep24", "863ddcb7c6159b43e7461a72c59e4fe93d7f24ae"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep25", "d85f20fbc5831d7978f9778d2e14f8f773c76108"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep26", "b9a16d4fff446d7cc90820341cdf2ffe491ab19f"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep27", "75dad27e1848fb821710f44abfd2599aaa215999"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep28", "c7e24b50594a2ca640780514adeb1582cbae9280"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep29", "c5eb860fa4cf6a70857408a89a68553259f08cf3"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep30", "2be01480dc02c920e98d7c73052d320afb037e5a"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep31", "78f6f6f761f8732efa9a3c535de26d5d546bcf1d"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep32", "317758823efde2303bfcb20ca8b3689893b2f1eb"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep33", "8543a83130f73443bbf97b161fa421fe36a0d9d4"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep34", "0e2173dc01272e5316b3db5e1bc252a869862ce1"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortStep35", "43f86d8bd3ec9644406c0a39cf4908728b0f6d52"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourShortTo36Support", "1d10b2164b33f287b1a8c54c69786acf222630ef"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongLevels", "b6f58e4be9869e102df2de2c8af55664dc512e55"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep21", "a1133c5dcb489cc6a6eda72739995f5f670fed3d"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep22", "3adc7018c6108543c677e02570cf1415e6fba541"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep23", "61265a3d7155922b9dc8217f477d109fb03f9678"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep24", "20a0f81abde9147d972187ab062fa1170eee08e6"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep25", "c5c284209e2eaf4587f850f25e7abb772827df4b"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep26", "5ef1f93820c76c72e260ab20e2c885da4fab63b9"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep27", "c4ce807805a14e45bdc512c816b8c8b174bc40b2"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep28", "26fa698ab425a5ae3c872279d6070bed865a319a"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep29", "ab5fe8962679afce6be08a019e59910ba34c9123"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep30", "5d9d21766a13b2040b8330570f6594161fa3819a"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep31", "4459374da08ecc0f1385b26545684968b5bbc4c6"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep32", "5d5fca8c4d13a156cee93cc07838280d43ca69d6"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep33", "d773c5d5365103527ad0748966e7cec72bdfe0a1"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep34", "245e00cc24b1cdbc383f731afb86e0ee1883424a"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep35", "2af8ad88327afe3c11e8a45edafc31234d6124f5"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep36", "7b6cbc7f253492da65e8bd2187b3f735e2b52a08"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep37", "e9e9572b87cfaece49ebd51d6a2c9f0a3f1f0ece"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep38", "728f8844f90b525cb6f4d506178a1a41f525fc37"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep39", "c32728e0715f7d6531f84344bc56ee0b20bdff0c"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep40", "b7623c84d6421960d626f39c0ae41b39b70fb4f5"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep41", "b958b5d957ba566bba187c8d046e2593c255b8f6"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep42", "34a2dc72ac1147a1550b11c59b6b01aa8f706b8b"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep43", "f1e8decf7faf2cc442396b04451634bb041d00b2"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep44", "08984364120f0d2ac266160d7672055a5da398ff"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep45", "7647996ee30a2d53607c9085aff6561d5e8247a8"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep46", "d38b5c82c2bc9a85d56810f9cd1be40632e6caf1"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep47", "8d364a84cb741aac037866979435844d0ef7cc2a"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep48", "da9de9668849034760c2f230af385c95a3204296"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep49", "88a2d693c5f092754987d0d90a167c58467d5c26"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep50", "06c5e235775fb506b35609f814654ef2aae2deb4"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep51", "29b4ce68308152bf7c2b62e6296770ef7b8335f5"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongStep52", "963b6be5880c3592128644dac56acbff0087e21a"),
    ("P196.W20ScalarT240.Terminal21TwelfthFourLongTo53Support", "0f7a13c79c64894825707590cf59c7a7a0c4855a"),
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthFourCut", "a60213bdcf90e456a91d769364ab4203df31f357"),
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthFiveSupport", "1e221cfa7ebdb7afee80b2413359972247ef4189"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstLevels", "d575579d3c448295ebea9c52bcdc4384acc0d4fc"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep21", "533a3a1725c67624877a6f370225bdebf643e706"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep22", "9445c921072cb25b102e069cd1fa970743158b3e"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep23", "a5586c376d48d326f78aa8cdc9df7deaec4ff972"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep24", "0e016699ead5b6ad4018634ad3958078e02f3284"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep25", "bb4d4b60c42f39d547e55ae45ceeffbbc36dab1b"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep26", "2ca8cce629708c4d0986432128944522b5445c24"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep27", "a6ffc9800248bf3753ef10035b7818deca1adb74"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep28", "cc8e2e72966a801f32e867a61fe479e3105e0152"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep29", "5f55cf83f8200939f081cce14c50dd45746a4f54"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep30", "76dc3a543b15f57f13d48f7aa0911a8e3783dd96"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep31", "7504178ad81c6a7c801415ad7e68ea96cecd8756"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep32", "44cff571e2a50bc077813d55b31e9aaa2b712e62"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep33", "ffca0b09999a26a34e6598b231795d444213fa5d"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep34", "a9e0fec005f4d49848f55bf8c3da30708cf6dd43"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstStep35", "d650c31ed167e772a5078fce92880d41ad58e9c2"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveFirstTo36Support", "dfba65ed22b454e8a096ebc5cda4ac9c41b8c2da"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondLevels", "7a5f57f6fa6d77af6b0385400fe8ca3fe8bd87f1"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep21", "2ad25ff59e8dde4875f466a9a080eb7b2bb26d64"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep22", "5be181ebc89eaf982e5b8b1500226b4e86fb2f2d"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep23", "20d55cb57642a353b5a8c2e83414a4b41c72f6ac"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep24", "2b5e80c8e38b04cafa6f1f6e2ac9ded1d53eeb7d"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep25", "f65a43a7017cb0b09c728900c73a0b5bacacd182"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep26", "9f5a029f8bdc9cd302cdf67da280ea599e7ffd46"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep27", "f3939356fee623c622b2f70022bc11b1652a423e"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep28", "3dd8f6588c02747c64f3c6a70349bd8cb8a9d588"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep29", "d669660c3c3f544f7fd82cba381abd957a7fe13b"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep30", "97ab4d1afdf0fdbea943fd8b12da3e8cbc1244a3"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep31", "d72d0757ae992126486ed0fc46bb451f42b5b023"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep32", "934de19c5fcd44948d19d29daf2f992598d1b3a4"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep33", "6a09d354617073245cedaa35930aaec2510f56d9"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep34", "cb85649f3ff8e906e4ea52335cbaae2cf720a352"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondStep35", "07660a7053b76ca89d8601554d80e5a5f2a0c0bb"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveSecondTo36Support", "bcf01e4bca7739fb1f8cfe03af619da0cb8c2f22"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdLevels", "532a07503cec5d6377f8999005d2d22d1ed62544"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep21", "a5b673542217a657e76b91c4dc1283c5f2f04762"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep22", "e2b19d4713cf1768fad19097ed784c06befe83bc"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep23", "cf3594720a5b72aaa0542577820f9158d61420d9"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep24", "9295ae2276d588e8e3716a907ffcfd3dc54e8c7a"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep25", "d4b311f0f3f45d74f511221552392249655e7c93"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep26", "4a52057b33f5f6059f31a996f963d4876ff1bd64"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep27", "d64d680e2c13d28e325f035bf8d4d117897836dd"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep28", "21bd8f6cb4423ed2303a75b5c10bd5c89a0c7eb4"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep29", "9cc9756c0fabda4d730c3268dd03185a7a6d101f"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep30", "f6859102faa0c59de2ce17d2798d5d8b184baa80"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep31", "516dd0cc22626226dcecc7fd734bc571de7fbb96"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep32", "9dbde24bbae8385df5774a15dfd2e28781a1758c"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep33", "e65266f6a4eecf1fcff20b46b63f505f5bf4d0ce"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep34", "a002d30743b43d388a0691ec0ad8450ad1a07f49"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep35", "82c2bd32bf45d9e1b73d1242b352ee1d7fbd1296"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep36", "bcc1e9547d2d9bbf9e50e3633e4b84e7b231737f"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep37", "ac3ec7682d87abd280060bfa52b8910d79580257"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep38", "2b5001def330d8d5df3086181dbb4cccca9a909f"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep39", "ef8f834ecf06745b9dfeaa2466eb4a72e24278e2"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep40", "00c85ca278f266be02227693f78f9b2224d513e3"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep41", "87f56765a8c197ca8a79725693a55696bbaad360"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep42", "b29d5ee0c221806a5638fe006077efa922cac63d"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep43", "7231abcd55fe4dd653785eb484bddeaa828ff218"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdStep44", "4f8b23d8ac25c7fb055ca663a95983aae9a3665c"),
    ("P196.W20ScalarT240.Terminal21TwelfthFiveThirdTo45Support", "0109500f1947301eff1110b157438cf99a3d0df7"),
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthFiveCut", "f1f406016f369b242e1eab35a6eaff5b32291d09"),
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthSevenSupport", "511f03108b3687a0ef8f260b72712c360edad896"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortLevels", "66fdcfd917d3b60bf567b844d73e809faa2b62cd"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep21", "a73393df75ec4c7f62b4da2eafc06e1e3abe028d"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep22", "02a73a24e67f7f65a7b3f194db96899acf2e8e1c"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep23", "a31cc8004e5b75528c87f2eb046cb269f7fa7041"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep24", "79952a4dcaad1f154f357c75d71426baf923d4af"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep25", "30215b49b02530521fd48b852d9b839965d6fe16"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep26", "3785154cd152132877345202d7b6d95c71b62986"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep27", "81a806d691ee36061d46a102fd43dde9f66cd9e3"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep28", "e9469d285cab5a20c19d58aad231e3fd079da9b8"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep29", "64e0818c8c8819a85944e52d321f533d9151e7cc"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep30", "b020ffc10b61e951a83c98fa1100b9cfd765a13e"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep31", "9a791f759f6e9291891632d3ed5ec7461609881a"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep32", "1bf7ee85515a9770990209be7e70facf7bab9c9d"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep33", "825f6b58d078583655955fe11c94422890de3323"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep34", "27214aa10f11c48d8f2d868b0c77a4c4bf61ff70"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortStep35", "c14c5f1ed5277c93031b16f4f7fb0056bd6e451f"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenShortTo36Support", "e46292235705076b4adcde2b05354b4cb3654e11"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongLevels", "fc89dd90b81567c38a2ff600e8cf6343372abb03"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep21", "a692d94e76f0621bced24895ca66364fca6acade"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep22", "d61fbf567ec51d4bdb1983d969aa7be8229e6a6d"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep23", "ea1ccf8b16ade4ee2930819cd039e25c8ea61833"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep24", "00669e75c688c0b64b10eaba79e47e0423ffebb5"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep25", "39e9308147ad60e963d90a6d8a019dcb5742c1bb"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep26", "1cab183e0c871f80360953ff1e0c5d7a53a087a8"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep27", "aad2723bb22a1bbd15dafdea2d13700eda8d0a79"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep28", "5b811dc745dc55ecab9f6839b22318d0e09e550b"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep29", "4b141cb2bf41773e13740bd89896c5493bca0a0d"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep30", "29be130ec14b1e6e7f46c8d071ed211cfa0f6a10"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep31", "a4332898a150412da1ca9501613f912052f2fc85"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep32", "fea35d26ee6256bd0969a81c52ff78366da2fb30"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep33", "b902a1ed2b01a7c07adbcd3c9ca2d5e4f2067bdd"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep34", "2d742794b2cbca442133c6c608a847d84fe90c9e"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep35", "0fa68d9f1cd646dff20dd37f27b6f3e6174adcb2"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep36", "506974171bc5ec8c879fb79d6a06fd5ecb5afbdb"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep37", "01957749a5dac7c1b8dc97c334e70b650c2378d2"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep38", "202eb1887057a6b7763fdb10d160dcc36f3fdfc2"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep39", "652db29e01bd4f98c745245929b94391d4e2badb"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep40", "c889be03e2ba505f17c90365120c0699df1ccace"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep41", "5e3bc51c89ce39bde41de15c6a33eb47514be1f7"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep42", "2f7a67c1c314d94003c50bf01a3c64af39bdac53"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep43", "95a2a9d982c34c7627e99428f26c775e9fe2689e"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongStep44", "15616991e1d9d6e2909c0aef6f22fa44a1520db0"),
    ("P196.W20ScalarT240.Terminal21TwelfthSevenLongTo45Support", "2846b491973ebeeda6f6c2c95b1987ce9ef11c1b"),
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthSevenCut", "3803940d3775fbc26ee771d80fbd0fccc518a554"),
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthNineSupport", "d2564edd943e5e3c397f024ff63a8ec2cd2fc94d"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortLevels", "08ebe4917904aba888c763e824fd16b185fd082c"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep21", "6e13a115f1d7c99bf52fd0f7334c50a3875508d1"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep22", "8dc4dd40719b25ea0f1e3fce86441516a1c78168"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep23", "03538892fe99ceaa38484591baba134c3098e7df"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep24", "b4215a38a88dff60ba8cdc657d9612fdb6eff953"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep25", "9e3633bbd99f49bb969a773667048000e8cc0994"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep26", "f36f669b6d57388c922890d406f9ff324e08f60b"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep27", "1cdf4f3f7c4539cc0813794da5ba56e792e9e7ae"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep28", "e09deac3f870d3566d52eb5668f007ef7ae2394d"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep29", "94ca7ad62efe77ed01f08db850401d0b45df79c4"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep30", "dd2f4e7638dba845151768c1090b2fcb99b9c4e8"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep31", "ec49f14773ef2d97be0caae26e2a8915e0d1c390"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep32", "70cd0d7f78106016e9c5e120f3ecaa8121c3febf"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep33", "e37fd09e57ff6d48cac2cf3fe7dfec857ce50a22"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep34", "34c92d0376c0dcc1cb431b1aeea97f87662ae99a"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortStep35", "2b3e4adab9b4c82f543e13dac77e018e791b4a47"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineShortTo36Support", "13c3c14c8db662f84a7ba54ef658cbb50285f273"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongLevels", "185c203e9ea3dff751f21d94ebb0bafe2945d7ad"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep21", "2ad2ab966e7c555367d5113ce26c8d203aeae654"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep22", "2fad51cb17d762b7247ed69ae1cf224e0d5a1855"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep23", "0d3d6e038505f67d68e64d3e9a38e65b2fcbec7f"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep24", "3c735055a29bbaefd0cf92f3abc5eb1a33656a93"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep25", "39098c760c022d68fcd504db1593c26e53a05418"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep26", "f580ecf417b58254a195dc04a7e35c59878ee06b"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep27", "6b801f16c49059e014ebcec91f2b61fc1b75fba7"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep28", "2dd2e2e18b5139349ac09968cfaa61b711b9f594"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep29", "89972a8fd340504a92b23e71b517fa9f03220ae4"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep30", "672c9324dc4aa941f9eae4f15d4dfbbc49d7c400"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep31", "535a13c6aaa8fced97697d78c72fe87290cb0189"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep32", "e1b3a6594f656b95cb1bc1c34e4ed064793a1680"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep33", "5ff4c8c406ee007a1fff040a1182512f005a05d3"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep34", "d44e6a1feece2bfe2bed8ed8d7afb2586dbc2125"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep35", "fb527e956f08ff6c217609807e026f256d037b34"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep36", "91a4a88f202e847eff66545dfd7495ca3a7c6d3e"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep37", "c1365fe0c4942c073585a463efbb32064766e4c6"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep38", "b497a27a3f8eab630f2891ffef824641bf690bbc"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep39", "d56751ee9bb9d7a5a46deb77e5c2d516ae23db3b"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep40", "ab24f4eaa86f54fa200c34d3c6989d8fcb406a94"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep41", "ec1f8acf756bc1be66929ebb2f83ae988944a924"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep42", "6c8064adefb5ca23e4da99ff69f1bab14ac611e5"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep43", "2d85039c2f84560373a33812737ec844064d9d66"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep44", "420f2d64562b7e8087ef9611ece3e93db6a4abb9"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep45", "cfabad8b830d2cbc3adbaee5280729f7e00739af"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep46", "dfc356bb2fc8c6d626932904d8831508c9b7ae84"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep47", "a403a9292ab9a13dc77af5900675625fa91d8b76"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep48", "b07bfe151b6b49c55e4e29cf2c99239b5007bee7"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep49", "9ec184d8a401448e529f8e131aeceed4a25e7b4f"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep50", "200502be902f48e86158d8fee4fb47684f6daf36"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep51", "27a810ca82abe8606a48d21ebd000f339c7152bb"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongStep52", "ea4d400050184c5202e16305b6f38bb363c3ef1a"),
    ("P196.W20ScalarT240.Terminal21TwelfthNineLongTo53Support", "d579e726f71b67449c130034024afaff454985d0"),
    ("P196.W20ScalarT240.Terminal20TwelfthSixBoundary", "4bf7f9d2bde1e1ff7f23521c3d3fb622f0a76f74"),
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthNineTransport", "4c569b676ce523ba0c29213fcf500ca79ab3ad07"),
    ("P196.W20ScalarT240.Terminal20TwelveFiveTwelfthSupport", "8fec8cfe1bfc9ed2a6f2b32a10e759762b16af02"),
    ("P196.W20ScalarT240.Terminal20TwelveFiveTwelfthProfile", "faa209c319ba0504c42b299774082f4085e21d89"),
    ("P196.W20ScalarT240.Terminal20TwelveTwelfthNineCut", "991d04209cca974ec90adafc1e8cb424beb1b7fa"),
    ("P196.W20ScalarT240.Terminal20TwelvePhase27Guard", "6b820e49b378aaea76f013011d10198297a0c4ce"),
)
PREVIOUS_SOURCE_PINS = dict(SUBJECTS)
OFFICIAL_AUTHENTICATION_BASIS = {
    "git_blob": "94bde0aed28def17d7f73a6892972297475c6bfc",
    "bytes": 367622,
    "sha256": "f0fa1798c2473d63a63b1e59805ab8f3708ca1563fb77303456c0cf1b86f5d5e"
}
SELECTED_OFFICIAL_MODULES = (
    "P196.W20ScalarT240.Terminal20TwelveFiveOneForced",
    "P196.W20ScalarT240.Terminal20TwelvePhase45Survivor",
    "P196.W20ScalarT240.Terminal20TwelveWidthTwelve",
    "P196.W20ScalarT240.Terminal37N12FifteenTerminalProfile",
    "P196.W20ScalarT240.Terminal45TenNineCut",
    "P196.W20ScalarT240.Terminal45TwelveFourteenCut",
)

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

COMPLETED_OFFICIAL_FIELD = {
    "git_blob": "5b6d9650c37422b11088bd1fd9d9e2d2e8101023",
    "bytes": 30239,
    "sha256": "d1f5b7233b8748581094536600dd276c9065941c79f66479bcfe7ddc9ded490e"
}

COMPLETED_OFFICIAL_RESULT = {
    "git_blob": "35701685a94a851614390e3a68f329f42fa2ad83",
    "bytes": 172144,
    "sha256": "0a65556130c644fa4f7d0b9c1c594c3b7aa5dbb1475701421d8ee0ecac189393"
}

COMPLETED_OFFICIAL_AUTHENTICATION = {
    "git_blob": "a03108bd5fd78e23e06cc425f3412e64ac892f73",
    "bytes": 18572,
    "sha256": "66fdcc4ac72ab990164b35891c7a9b83a74d3e40a29e5dde4ea5e29db2f5c8bc"
}

COMPLETED_OFFICIAL_CUSTODY = {
    "commit": "c84fb4adbdad8e7772b66508a801d61e91f1a489",
    "tree": "fb5150ca6e4e89e91c57db1e413870695bc3e367",
    "sole_parent": "39f682f53e24f174c91493e0ba199e7527ee44fe",
    "owned_prefix": "research/checkpoints/494839-cp114-six-source-verification/success/51908448145",
    "owned_files": 47,
    "manifest": {
        "git_blob": "381e726202569412ff5fca08f1ab4cd8fd74a286",
        "bytes": 12376,
        "sha256": "1886d00e309c1a21da8b98801b6842381ced93941d42f27e446f1e5daad33caf"
    },
    "publication": {
        "git_blob": "39a078e133ac57a3c4bb935aa7a4abeb32bf1716",
        "bytes": 1913,
        "sha256": "950fb81ec0166249dcf412dd1e0319680f9d73a4ddb80ec24efba474aa3dc903"
    }
}

COMPLETED_OFFICIAL_OBJECTS = {
    "P196.W20ScalarT240.Terminal37N12FifteenTerminalProfile": {
        "source": {
            "bytes": 19260,
            "git_blob": "d4f11f35805f505eff29998dc6bd99bd647a1bff",
            "sha256": "a7cbf3364d40e11275950d1a5d5e353c7aba8a1c226fe7fad617a67e9f2f4588"
        },
        "object": {
            "bytes": 1423584,
            "git_blob": "e5452a838706ff1678ed62abdc00a0ff1926ebd9",
            "sha256": "77c4561b7cfd6d357c6abddbda1fa4816dbb504ce033d92dd772ae05e68e16dd"
        },
        "elapsed_seconds": 8.531414958,
        "axiom_commands": [
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.seedCover",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.offsetCover",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.step37",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.step38",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.step39",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.step40",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.step41",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.step42",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.step43",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.step44",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.finalProfile",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.caps_phase37_labeled_terminal_profile",
            "W20ScalarT240.Terminal37N12FifteenTerminalProfile.caps_phase20_low_twelve_phase45_correlated_profile"
        ]
    },
    "P196.W20ScalarT240.Terminal20TwelvePhase45Survivor": {
        "source": {
            "bytes": 4583,
            "git_blob": "34180b8aa783fff2fb5da28904b0f15c3354c04c",
            "sha256": "0ff3637745cc9f2645ef8cf675044bc8660f20bcf0252bb5056b41f8f5f42eca"
        },
        "object": {
            "bytes": 112296,
            "git_blob": "7c0a892fc70d2aeb428cb441ba5ba6da2d12e011",
            "sha256": "3d718ce541dbb97e19158be6c6e6c7104030e10f25971e863628240612472843"
        },
        "elapsed_seconds": 1.9094616620000124,
        "axiom_commands": [
            "W20ScalarT240.Terminal20TwelvePhase45Survivor.caps_phase20_low_twelve_phase45_survivor",
            "W20ScalarT240.Terminal20TwelvePhase45Survivor.caps_phase20_low_twelve_correlated_survivor"
        ]
    }
}

COMPLETED_OFFICIAL_TRANSPORTS = {
    "P196.W20ScalarT240.Terminal37N12FifteenTerminalProfile": {
        "kind": "raw",
        "pin": {
            "bytes": 1423584,
            "git_blob": "e5452a838706ff1678ed62abdc00a0ff1926ebd9",
            "sha256": "77c4561b7cfd6d357c6abddbda1fa4816dbb504ce033d92dd772ae05e68e16dd"
        },
        "retained_commit": "c84fb4adbdad8e7772b66508a801d61e91f1a489",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/success/51908448145/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal37N12FifteenTerminalProfile/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "381e726202569412ff5fca08f1ab4cd8fd74a286",
            "bytes": 12376,
            "sha256": "1886d00e309c1a21da8b98801b6842381ced93941d42f27e446f1e5daad33caf"
        },
        "authentication": {
            "git_blob": "a03108bd5fd78e23e06cc425f3412e64ac892f73",
            "bytes": 18572,
            "sha256": "66fdcc4ac72ab990164b35891c7a9b83a74d3e40a29e5dde4ea5e29db2f5c8bc"
        },
        "reference_publication": {
            "git_blob": "39a078e133ac57a3c4bb935aa7a4abeb32bf1716",
            "bytes": 1913,
            "sha256": "950fb81ec0166249dcf412dd1e0319680f9d73a4ddb80ec24efba474aa3dc903"
        }
    },
    "P196.W20ScalarT240.Terminal20TwelvePhase45Survivor": {
        "kind": "raw",
        "pin": {
            "bytes": 112296,
            "git_blob": "7c0a892fc70d2aeb428cb441ba5ba6da2d12e011",
            "sha256": "3d718ce541dbb97e19158be6c6e6c7104030e10f25971e863628240612472843"
        },
        "retained_commit": "c84fb4adbdad8e7772b66508a801d61e91f1a489",
        "retained_path": "research/checkpoints/494839-cp114-six-source-verification/success/51908448145/raw/p196-cp114-six-source-evidence/subjects/P196.W20ScalarT240.Terminal20TwelvePhase45Survivor/ORIGINAL.olean.bin",
        "custody_manifest": {
            "git_blob": "381e726202569412ff5fca08f1ab4cd8fd74a286",
            "bytes": 12376,
            "sha256": "1886d00e309c1a21da8b98801b6842381ced93941d42f27e446f1e5daad33caf"
        },
        "authentication": {
            "git_blob": "a03108bd5fd78e23e06cc425f3412e64ac892f73",
            "bytes": 18572,
            "sha256": "66fdcc4ac72ab990164b35891c7a9b83a74d3e40a29e5dde4ea5e29db2f5c8bc"
        },
        "reference_publication": {
            "git_blob": "39a078e133ac57a3c4bb935aa7a4abeb32bf1716",
            "bytes": 1913,
            "sha256": "950fb81ec0166249dcf412dd1e0319680f9d73a4ddb80ec24efba474aa3dc903"
        }
    }
}

ALL_SIX_OFFICIAL_OBJECTS = {**ALL_REUSED_OFFICIAL_OBJECTS, **COMPLETED_OFFICIAL_OBJECTS}
ALL_SIX_OFFICIAL_TRANSPORTS = {**ALL_REUSED_OFFICIAL_TRANSPORTS, **COMPLETED_OFFICIAL_TRANSPORTS}
INLINE_COPY_LIMITS = {"stdio": 4194304, "original_object_envelope": 2097152}
INLINE_COPY_BYTES = {"stdio": 0, "original_object_envelope": 0}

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
    require(manifest["schema"] == "p196-z4579-phase27-original-restoration-v1", "restoration schema")
    require(manifest["status"] == "FROZEN_Z4579_PHASE27_RESTORATION_CONFIGURATION_PENDING",
            "restoration status")
    subjects = manifest["subjects"]
    require([(x["module"], x["source"]["git_blob"]) for x in subjects] == list(SUBJECTS),
            "exact 218 frozen source identities")
    require(sum(len(x["axiom_commands"]) for x in subjects) == 424, "424 source axiom commands")
    require(all(x["prior_status"] == "NOT_INVOKED" for x in subjects), "new subjects uninvoked")
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES) and
            manifest["completed_official_originals_pin"] == COMPLETED_OFFICIAL_FIELD,
            "exact authentication bases and six selected original modules")
    originals = manifest["original_objects"]
    foundation = manifest["foundation_bundle"]["selected"]
    require(len(originals) == 120 and len(foundation) == 112, "exact original-object partition")
    reused = {r["module"]: r for r in originals if r["module"] in ALL_SIX_OFFICIAL_OBJECTS}
    require(set(reused) == set(SELECTED_OFFICIAL_MODULES), "exact six needed official originals")
    for module in SELECTED_OFFICIAL_MODULES:
        expected, row = ALL_SIX_OFFICIAL_OBJECTS[module], reused[module]
        require(row["source"] == expected["source"] and row["object"] == expected["object"] and
                row["transport"] == ALL_SIX_OFFICIAL_TRANSPORTS[module],
                "immutable original-success import binding")
    restored = [x["module"] for x in originals + foundation]
    require(len(set(restored)) == 232 and not set(restored).intersection(dict(SUBJECTS)),
            "no subject preexisting object")
    reached = graph_order(manifest["imports"], list(dict(SUBJECTS)))
    require(reached == set(restored) | set(dict(SUBJECTS)) and len(reached) == 450,
            "exact transitive import closure")
    expected_scope = {"subjects": 218, "original_dependencies": 232, "accepted191_dependencies": 112,
        "other_original_dependencies": 120, "total_modules": 450, "new_source_axiom_commands": 424,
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

def authenticate_completed_official(manifest, original, authentication, custody, publication, historical):
    field = manifest["completed_official_originals"]
    require(manifest["completed_official_originals_pin"] == COMPLETED_OFFICIAL_FIELD and
            field["schema"] == "p196-z4579-completed-official-originals-v1" and
            field["status"] == "EXACT_TWO_ADDITIONAL_OFFICIAL_ORIGINALS_FOR_IMPORT_ONLY" and
            field["previous_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS,
            "completed official metadata field")
    require(field["result"] == COMPLETED_OFFICIAL_RESULT and
            field["authentication"] == COMPLETED_OFFICIAL_AUTHENTICATION and
            field["custody"] == COMPLETED_OFFICIAL_CUSTODY and
            field["original_run"] == 51908448145 and field["original_job"] == 160487920245 and
            field["original_attempt"] == 1 and
            field["original_head"] == "39f682f53e24f174c91493e0ba199e7527ee44fe",
            "latest official run and retained provenance")
    require(field["prior_official_originals"] == 4 and
            field["additional_official_originals"] == 2 and field["total_official_originals"] == 6 and
            type(field["source_invocations_requested"]) is int and
            field["source_invocations_requested"] == 0 and
            type(field["proof_replays_requested"]) is int and field["proof_replays_requested"] == 0 and
            field["canonical_acceptance"] is False and field["ledger_changed"] is False,
            "completed originals import-only boundary")
    require(historical["schema"] == "p196-cp114-four-official-originals-reuse-v1" and
            historical["status"] == "EXACT_FOUR_OFFICIAL_ORIGINALS_AUTHENTICATED" and
            len(historical["objects"]) == 4 and
            {r["module"] for r in historical["objects"]} == set(ALL_REUSED_OFFICIAL_OBJECTS) and
            historical["new_compile_count"] == 0 and historical["proof_replay_count"] == 0 and
            historical["canonical_acceptance"] is False and historical["ledger_changed"] is False,
            "complete historical four-original authentication")
    require(original["schema"] == "p196-cp114-remaining-two-verification-result-v1" and
            original["status"] == "TWO_REMAINING_SOURCE_OFFICIAL_VERIFICATION_PASS" and
            original["activation"]["commit"] == field["original_head"] and
            original["activation"]["run_id"] == "51908448145" and
            original["activation"]["run_attempt"] == 1,
            "latest official result identity")
    require(original["official_subjects"] == 2 and original["native_invocations"] == 2 and
            original["restored_original_count"] == 223 and
            original["restored_prior_official_success_count"] == 4 and
            original["reused_official_originals"] == historical,
            "latest original counts and exact four-object lineage")
    require(original["subjects"] == field["subject_rows"] and
            original["successful_subjects"] == sorted(COMPLETED_OFFICIAL_OBJECTS) and
            original["verified_original_cohort"] == sorted(ALL_SIX_OFFICIAL_OBJECTS),
            "complete latest two outcomes and six-original cohort")
    require(original["original_labeled_local_outcome"] == "UNKNOWN" and
            original["canonical_acceptance"] is False and original["ledger_changed"] is False and
            all(type(original[k]) is int and original[k] == 0 for k in
                ("old_source_compiles", "old_proof_replays", "old_kernel_object_keys_recomputed",
                 "original_actions_artifact_downloads")),
            "preserved unknown local outcome and no-repeat result")
    require(authentication["schema"] ==
            "p196-cp114-remaining-two-original-custody-authentication-v1" and
            authentication["status"] ==
            "PASS_EXACT_TWO_ORIGINAL_OBJECT_BYTES_WITH_CANCELLED_READER_PARTIAL_ZIP_TRANSPORT" and
            authentication["ready_for_selective_original_reuse"] is True and
            authentication["original_result"] == COMPLETED_OFFICIAL_RESULT,
            "latest selected-byte custody authentication")
    auth_original = authentication["original"]
    require(auth_original["run_id"] == 51908448145 and auth_original["job_id"] == 160487920245 and
            auth_original["run_attempt"] == 1 and auth_original["head_sha"] == field["original_head"] and
            auth_original["artifact_id"] == 17896439067,
            "latest original artifact identity without acquisition")
    require(authentication["reader"] == field["original_reader"] and
            authentication["reader"]["conclusion"] == "cancelled" and
            authentication["reader"]["complete_marker_observed"] is False and
            authentication["reader"]["reason"] == "UNESTABLISHED" and
            authentication["acquisition"] == field["original_acquisition"] and
            authentication["member_manifest"] == field["original_member_manifest"],
            "exact cancelled-reader history")
    require(authentication["zip_retention"] == field["original_zip_retention"] and
            authentication["zip_retention"]["declared_parts"] == 20 and
            authentication["zip_retention"]["retained_part_count"] == 6 and
            authentication["zip_retention"]["complete_original_zip_retained"] is False and
            authentication["zip_retention"]["original_zip_reopened"] is False and
            authentication["zip_retention"]["second_original_acquisition"] is False,
            "six-of-twenty ZIP custody remains explicitly incomplete")
    require(authentication["original_objects"] == field["authenticated_original_objects"] and
            authentication["selected_original_records"] == field["selected_original_records"] and
            all(type(authentication[k]) is int and authentication[k] == 0 for k in
                ("native_invocations", "old_proof_replays", "old_object_keys_recomputed")) and
            authentication["canonical_acceptance"] is False and
            authentication["ledger_changed"] is False,
            "complete selected original records without native custody work")
    require(custody["schema"] == "p196-cp114-remaining-two-original-permanent-custody-v1" and
            custody["status"] == "TWO_ORIGINAL_OBJECTS_COMPLETE_READER_CANCELLED_ZIP_PARTIAL" and
            custody["parent_commit"] == field["original_head"] and
            custody["owned_prefix"] == COMPLETED_OFFICIAL_CUSTODY["owned_prefix"] and
            custody["authentication"] == COMPLETED_OFFICIAL_AUTHENTICATION and
            custody["original_run"] == 51908448145 and custody["reader_run"] == 51911597083 and
            custody["manifest_member_count"] == len(custody["files"]) == 46 and
            custody["actual_owned_files_including_this_manifest"] == 47,
            "exact published custody manifest")
    require(custody["retained_selected_original_files"] == 4 and
            custody["retained_opaque_zip_part_count"] == 6 and
            custody["declared_opaque_zip_part_count"] == 20 and
            custody["complete_original_zip_retained"] is False and
            custody["reader_job_conclusion"] == "cancelled" and
            custody["reader_failure_cause"] == "UNESTABLISHED" and
            custody["additional_native_invocations"] == 0 and custody["old_proof_replays"] == 0 and
            custody["canonical_acceptance"] is False and custody["ledger_changed"] is False,
            "permanent selected-only custody qualification")
    require(publication["schema"] == "p196-cp114-remaining-two-custody-reference-publication-v1" and
            publication["status"] == "PUBLISHED_EXACT_FULL_READBACK" and
            publication["commit"] == COMPLETED_OFFICIAL_CUSTODY["commit"] and
            publication["tree"] == COMPLETED_OFFICIAL_CUSTODY["tree"] and
            publication["parent"] == field["original_head"] and
            publication["retention"] == COMPLETED_OFFICIAL_CUSTODY["manifest"] and
            publication["owned_files"] == 47 and publication["complete_two_raw_original_objects"] is True and
            publication["exact_final_reference"]["object"]["sha"] == COMPLETED_OFFICIAL_CUSTODY["commit"] and
            publication["new_native_invocations"] == 0 and publication["new_original_acquisitions"] == 0 and
            publication["ledger_changed"] is False and publication["canonical_acceptance"] is False,
            "completed original immutable publication receipt")
    subjects = {r["module"]: r for r in original["subjects"]}
    auth_objects = {r["module"]: r for r in authentication["original_objects"]}
    selected = {r["path"]: r for r in authentication["selected_original_records"]}
    retained = {r["path"]: r for r in custody["files"]}
    originals = {r["module"]: r for r in manifest["original_objects"]}
    field_rows = {r["module"]: r for r in field["original_object_rows"]}
    require(len(subjects) == len(original["subjects"]) == 2 and
            len(auth_objects) == len(authentication["original_objects"]) == 2 and
            len(selected) == len(authentication["selected_original_records"]) == 4 and
            len(retained) == 46 and len(field_rows) == 2 and
            set(subjects) == set(auth_objects) == set(field_rows) == set(COMPLETED_OFFICIAL_OBJECTS),
            "unique exact current original and selected metadata")
    records = []
    for module, expected in COMPLETED_OFFICIAL_OBJECTS.items():
        row, restored = subjects[module], originals[module]
        member = "p196-cp114-six-source-evidence/subjects/" + module + "/ORIGINAL.olean.bin"
        stdout_member = "p196-cp114-six-source-evidence/subjects/" + module + "/STDOUT.txt"
        require(restored == field_rows[module] and row["source"] == expected["source"] and
                row["source_git_blob"] == expected["source"]["git_blob"] and
                restored["source"] == expected["source"] and
                row["status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                "latest exact source and complete restoration row")
        require(row["object"] == row["retained_original_object"] == restored["object"] == expected["object"] and
                selected[member]["pin"] == expected["object"] and
                retained["raw/" + member] == {"path": "raw/" + member, **expected["object"]} and
                auth_objects[module] == {**row, "retained_member": member,
                                         "raw_custody_pin": expected["object"]},
                "latest original raw bytes and authenticated outcome")
        require(restored["transport"] == COMPLETED_OFFICIAL_TRANSPORTS[module] and
                restored["source_result"] == COMPLETED_OFFICIAL_RESULT and
                restored["original_run_id"] == 51908448145 and restored["original_job_id"] == 160487920245 and
                restored["new_compile_requested"] is False and restored["proof_replay_requested"] is False,
                "latest immutable import-only transport")
        require(row["execution"] == restored["original_execution"] and
                row["axioms"] == restored["printed_axioms"] and
                selected[stdout_member]["pin"] == row["execution"]["stdout"] and
                retained["raw/" + stdout_member] == {"path": "raw/" + stdout_member,
                                                    **row["execution"]["stdout"]},
                "latest complete measured cost, audit and stdout identity")
        process = row["execution"]
        require(process["returncode"] == 0 and process["termination"] is None and
                process["elapsed_seconds"] == expected["elapsed_seconds"] and
                process["wall_limit_seconds"] == 1200 and
                process["address_space_limit_bytes"] == 6442450944,
                "latest successful original execution")
        require(len(row["axioms"]) == len(expected["axiom_commands"]), "latest original audit count")
        for printed, name in zip(row["axioms"], expected["axiom_commands"]):
            require(printed["declaration"] == name and set(printed["axioms"]) <= ALLOWED_AXIOMS,
                    "latest retained exact declaration and allowed axioms")
        records.append({"module": module, "source": expected["source"], "object": expected["object"],
                        "original_execution": process, "printed_axioms": row["axioms"],
                        "original_raw_member": selected[member], "recompiled": False,
                        "proof_replayed": False})
    combined = historical["objects"] + records
    require(len(combined) == 6 and {r["module"] for r in combined} == set(ALL_SIX_OFFICIAL_OBJECTS) and
            not set(ALL_SIX_OFFICIAL_OBJECTS).intersection(dict(SUBJECTS)),
            "six original successes excluded from invocation")
    return {"schema": "p196-z4579-phase27-six-official-originals-reuse-v1",
            "status": "EXACT_SIX_OFFICIAL_ORIGINALS_AUTHENTICATED",
            "historical_four": historical, "completed_metadata": COMPLETED_OFFICIAL_FIELD,
            "current_original_run_id": 51908448145, "current_original_job_id": 160487920245,
            "current_result": COMPLETED_OFFICIAL_RESULT,
            "current_authentication": COMPLETED_OFFICIAL_AUTHENTICATION,
            "custody": COMPLETED_OFFICIAL_CUSTODY, "reader_conclusion": "cancelled",
            "complete_original_zip_retained": False, "retained_zip_parts": 6, "declared_zip_parts": 20,
            "objects": combined, "new_compile_count": 0, "proof_replay_count": 0,
            "canonical_acceptance": False, "ledger_changed": False}

def select_official_originals(manifest, basis, authenticated):
    require(manifest["official_success_authentication_basis"] == OFFICIAL_AUTHENTICATION_BASIS and
            manifest["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
            "selected official-original contract")
    require(manifest["prior_official"] == basis["prior_official"],
            "complete original verification and failure histories")
    require(authenticated["schema"] == "p196-z4579-phase27-six-official-originals-reuse-v1" and
            authenticated["status"] == "EXACT_SIX_OFFICIAL_ORIGINALS_AUTHENTICATED" and
            authenticated["new_compile_count"] == 0 and authenticated["proof_replay_count"] == 0 and
            authenticated["canonical_acceptance"] is False and authenticated["ledger_changed"] is False,
            "verified historical six-original receipt")
    records = {r["module"]: r for r in authenticated["objects"]}
    require(len(authenticated["objects"]) == 6 and set(records) == set(ALL_SIX_OFFICIAL_OBJECTS),
            "historical receipt exact six originals")
    originals = {r["module"]: r for r in manifest["original_objects"]}
    previous = {r["module"]: r for r in basis["original_objects"]}
    completed = {r["module"]: r for r in manifest["completed_official_originals"]["original_object_rows"]}
    require(len(originals) == len(manifest["original_objects"]) and
            set(originals).intersection(ALL_SIX_OFFICIAL_OBJECTS) == set(SELECTED_OFFICIAL_MODULES),
            "all six selected official objects are installed")
    selected = []
    for module in SELECTED_OFFICIAL_MODULES:
        row, expected = originals[module], ALL_SIX_OFFICIAL_OBJECTS[module]
        prior_row = previous[module] if module in ALL_REUSED_OFFICIAL_OBJECTS else completed[module]
        require(row == prior_row, "complete selected original metadata unchanged")
        record = records[module]
        require(record["source"] == expected["source"] and record["object"] == expected["object"] and
                record["original_execution"] == row["original_execution"] and
                record["printed_axioms"] == row["printed_axioms"] and
                record["original_execution"]["elapsed_seconds"] == expected["elapsed_seconds"] and
                record["recompiled"] is False and record["proof_replayed"] is False,
                "selected original source, object, audit and measured cost")
        require(row["transport"] == ALL_SIX_OFFICIAL_TRANSPORTS[module] and
                row["new_compile_requested"] is False and row["proof_replay_requested"] is False,
                "selected original transport without recompile")
        selected.append(record)
    require(not set(SELECTED_OFFICIAL_MODULES).intersection(dict(SUBJECTS)),
            "selected original must not be a subject")
    return {"schema": "p196-z4579-phase27-six-selected-official-originals-v1",
            "status": "SIX_SELECTED_OFFICIAL_ORIGINALS_AUTHENTICATED",
            "authentication_basis": OFFICIAL_AUTHENTICATION_BASIS,
            "completed_authentication": COMPLETED_OFFICIAL_FIELD,
            "selected_modules": list(SELECTED_OFFICIAL_MODULES),
            "objects": selected, "historical_originals_authenticated": 6,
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
    require(inventory["selected_object_files"] == 112 and
            inventory["declared_regular_bytes"] == bundle["cache_regular_bytes"],
            "foundation restoration totals")
    receipt = {"retained_commit": bundle["retained_commit"], "original_run_id": bundle["original_run_id"],
        "archive_sha256": archive["zip_sha256"], "archive_bytes": size, "inner": inner_pin,
        "inspection": inventory, "decompression": process, "selected": bundle["selected"],
        "original_actions_artifact_downloads": 0, "new_scoped_inner_streams": 1,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "ledger_read_or_installed": False, "old_acceptance_reclassified": False}
    atomic_json(output / "FOUNDATION_RESTORATION.json", receipt)
    progress.update(status="EXACT_112_ORIGINALS_RESTORED", selected_objects=112)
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
        expected = command if command.startswith(namespace + ".") else namespace + "." + command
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
    bucket = "original_object_envelope" if kind == "original_object_envelope" else "stdio"
    require(type(INLINE_COPY_BYTES[bucket]) is int and
            0 <= INLINE_COPY_BYTES[bucket] <= INLINE_COPY_LIMITS[bucket],
            "aggregate inline-copy accounting")
    if size > INLINE_COPY_LIMITS[bucket] - INLINE_COPY_BYTES[bucket]:
        return {"kind": kind, "module": module, "status": "COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY",
                "bytes": size, "log_byte_limit": byte_limit, "log_emitted": False,
                "reason": "AGGREGATE_INLINE_COPY_LIMIT", "aggregate_bucket": bucket,
                "aggregate_limit_bytes": INLINE_COPY_LIMITS[bucket],
                "aggregate_emitted_bytes": INLINE_COPY_BYTES[bucket]}
    data = path.read_bytes()
    require(len(data) == size and len(data) <= byte_limit, "retained text stable bounded bytes")
    INLINE_COPY_BYTES[bucket] += len(data)
    whole = pin_bytes(data)
    count = max(1, (len(data) + 262143) // 262144)
    header = {"schema": "p196-z4579-phase27-retained-text-parts-v1", "kind": kind, "module": module,
              "whole": whole, "parts": count, "part_byte_limit": 262144}
    def emit(marker, value):
        raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        print(marker + base64.b64encode(raw).decode(), flush=True)
    emit("P196_Z4579_PHASE27_RETAINED_BEGIN_BASE64=", header)
    parts = []
    for index in range(count):
        chunk = data[index * 262144:(index + 1) * 262144]
        part = {"index": index, **pin_bytes(chunk)}
        emit("P196_Z4579_PHASE27_RETAINED_PART_BASE64=",
             {**header, "part": part, "content_base64": base64.b64encode(chunk).decode()})
        parts.append(part)
    complete = {**header, "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                "part_pins": parts, "log_emitted": True}
    emit("P196_Z4579_PHASE27_RETAINED_END_BASE64=", complete)
    return complete

def main():
    root = Path(os.environ.get("GITHUB_WORKSPACE", ".")).resolve()
    output = Path(os.environ["RUNNER_TEMP"]) / "p196-z4579-phase27-source-evidence"
    require(not output.exists(), "existing run output refused")
    output.mkdir(parents=True)
    work = Path(os.environ["RUNNER_TEMP"]) / "p196-z4579-phase27-source-work"
    result = {"schema": "p196-z4579-phase27-source-verification-result-v1", "status": "SETUP_STARTED",
        "original_labeled_local_outcome": "UNKNOWN", "official_subjects": 218,
        "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
        "canonical_acceptance": False, "ledger_changed": False,
        "subjects": [{"module": m, "source_git_blob": s, "status": "NOT_INVOKED"} for m, s in SUBJECTS]}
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
        require(cfg["schema"] == "p196-z4579-phase27-source-verification-inputs-v1", "configuration schema")
        require(cfg["source_checkpoint"] == "0b436b0f2d4b92c5098713960af19daec5590e50",
                "source checkpoint")
        verify_bytes(Path(__file__).read_bytes(), cfg["controller"], "controller")
        verify_bytes((gate / "tests.py").read_bytes(), cfg["tests"], "controller fixtures")
        raw = (gate / "RESTORATION.json").read_bytes()
        verify_bytes(raw, cfg["restoration"], "restoration manifest")
        manifest = strict_json(raw)
        restored_modules = validate_scope(manifest)
        require(cfg["scope"] == manifest["scope"] and
                cfg["source_checkpoint"] == manifest["source_checkpoint"],
                "configuration and restoration scope")
        require(cfg["completed_official_originals"] == COMPLETED_OFFICIAL_FIELD and
                cfg["selected_official_modules"] == list(SELECTED_OFFICIAL_MODULES),
                "six-official-original configuration")
        require(cfg["evidence"]["bounded_original_text_log_copy"]["aggregate_limits_bytes"] ==
                INLINE_COPY_LIMITS, "aggregate inline-copy limits")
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
        completed_field_raw = (gate / "COMPLETED_OFFICIAL_ORIGINALS.json").read_bytes()
        verify_bytes(completed_field_raw, COMPLETED_OFFICIAL_FIELD, "completed official field")
        require(strict_json(completed_field_raw) == manifest["completed_official_originals"],
                "complete frozen additional-original metadata")
        completed_result_raw = git_blob(COMPLETED_OFFICIAL_RESULT, token)
        completed_auth_raw = git_blob(COMPLETED_OFFICIAL_AUTHENTICATION, token)
        completed_custody_raw = git_blob(COMPLETED_OFFICIAL_CUSTODY["manifest"], token)
        completed_publication_raw = git_blob(COMPLETED_OFFICIAL_CUSTODY["publication"], token)
        result["authenticated_six_official_originals"] = authenticate_completed_official(
            manifest, strict_json(completed_result_raw), strict_json(completed_auth_raw),
            strict_json(completed_custody_raw), strict_json(completed_publication_raw),
            result["authenticated_prior_official_originals"])
        result["reused_official_originals"] = select_official_originals(
            manifest, basis, result["authenticated_six_official_originals"])
        (output / "COMPLETED_OFFICIAL_ORIGINALS.json").write_bytes(completed_field_raw)
        (output / "COMPLETED_OFFICIAL_RESULT.json").write_bytes(completed_result_raw)
        (output / "COMPLETED_OFFICIAL_AUTHENTICATION.json").write_bytes(completed_auth_raw)
        (output / "COMPLETED_OFFICIAL_CUSTODY.json").write_bytes(completed_custody_raw)
        (output / "COMPLETED_OFFICIAL_PUBLICATION.json").write_bytes(completed_publication_raw)
        atomic_json(output / "HISTORICAL_SIX_ORIGINAL_AUTHENTICATION.json",
                    result["authenticated_six_official_originals"])
        (output / "PRIOR_OFFICIAL_RESULT.json").write_bytes(prior_result_raw)
        (output / "PRIOR_OFFICIAL_AUTHENTICATION.json").write_bytes(prior_auth_raw)
        (output / "CURRENT_OFFICIAL_RESULT.json").write_bytes(current_result_raw)
        (output / "CURRENT_OFFICIAL_AUTHENTICATION.json").write_bytes(current_auth_raw)
        atomic_json(output / "OFFICIAL_ORIGINAL_REUSE.json", result["reused_official_originals"])
        atomic_json(output / "HISTORICAL_FOUR_ORIGINAL_AUTHENTICATION.json",
                    result["authenticated_prior_official_originals"])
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
        for row in manifest["original_objects"]:
            require(time.monotonic()-restore_started <= 1800, "original restoration wall limit")
            data = git_blob(row["transport"]["pin"], token)
            original = decode_object(row["transport"], data, row["module"], row["object"], row["source"])
            copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])
            original_records.append({"module": row["module"], "source": row["source"],
                "object": row["object"], "transport": row["transport"]["pin"],
                "qualification": row["qualification"], "new_compile": False})
            atomic_json(output / "RESEARCH_RESTORATION.json",
                        {"status": "IN_PROGRESS", "restored": original_records})
        actual_files = {p.relative_to(old_library).as_posix() for p in old_library.rglob("*") if p.is_file()}
        require(actual_files == {module_file(m, ".olean").as_posix() for m in restored_modules},
                "exact 232 restored import files")
        for path in old_library.rglob("*"):
            if path.is_dir():
                path.chmod(0o555)
        old_library.chmod(0o555)
        atomic_json(output / "RESEARCH_RESTORATION.json",
                    {"status": "EXACT_120_ORIGINALS_RESTORED", "restored": original_records,
                     "source_compiles": 0, "proof_replays": 0, "canonical_acceptance": False})
        result["restored_original_count"] = 232
        result["restored_prior_official_success_count"] = 6
        import_library = work / "import-lib"
        result["shared_import_root"] = prepare_shared_import_root(
            old_library, new_library, import_library, restored_modules, set(dict(SUBJECTS)))
        atomic_json(output / "IMPORT_ROOT.json", result["shared_import_root"])
        lean, toolchain = download_toolchain(cfg["toolchain"], work, output, token)
        result["toolchain"] = toolchain
        result["status"] = "VERIFYING_218_NEW_Z4579_PHASE27_SUBJECTS"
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
                    row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS", axioms=audit)
                    passed.add(module)
                    object_path.chmod(0o444)
                except BaseException as error:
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
        result["status"] = "EXACT_218_NEW_SOURCE_OFFICIAL_VERIFICATION_PASS" if len(passed) == 218 else "SUBJECT_FAILURES_PRESERVED"
        result["successful_subjects"] = sorted(passed)
        result["verified_original_cohort"] = sorted(passed | set(SELECTED_OFFICIAL_MODULES))
        result["native_invocations"] = sum("execution" in row for row in result["subjects"])
        exit_code = 0 if len(passed) == 218 else 1
    except BaseException as error:
        result["status"] = "STOPPED_WITH_PRESERVED_EVIDENCE"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        (output / "CONTROLLER_TRACEBACK.txt").write_text(traceback.format_exc())
    finally:
        for pid in tuple(ACTIVE):
            kill_group(pid)
        result["controller_elapsed_seconds"] = time.monotonic()-START
        result["github_metadata_or_retained_blob_requests"] = len(HTTP_CALLS)
        result["original_actions_artifact_downloads"] = 0
        result["aggregate_inline_copy"] = {"limits_bytes": dict(INLINE_COPY_LIMITS),
                                           "emitted_bytes": dict(INLINE_COPY_BYTES),
                                           "complete_files_retained_in_artifact": True}
        result["permanent_intake_owner"] = "runtime_setup; one original outcome intake after this job"
        atomic_json(output / "HTTP_READS.json", HTTP_CALLS)
        atomic_json(output / "RESULT.json", result)
        encoded = base64.b64encode((output / "RESULT.json").read_bytes()).decode()
        require(len(encoded) <= 2 * 1024 * 1024, "result envelope limit")
        print("P196_Z4579_PHASE27_SOURCE_RESULT_BASE64=" + encoded, flush=True)
    return exit_code

if __name__ == "__main__":
    sys.exit(main())
