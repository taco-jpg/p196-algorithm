
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}



const EXPECTED = {
  "draft/OuterElevenTenEightSeventeenQOneTwoSupport.lean.txt": {
    "bytes": 20399,
    "sha256": "eb880effa10dfb6a6447a679f595329a400a026c66ce2e14302dd07e8e35ce95",
    "git_blob_sha1": "016fda2345d9300a24f2086cf531a2ce278f314c",
    "mode": "100644"
  },
  "draft/FullTypeAudit.lean.txt": {
    "bytes": 4105,
    "sha256": "cf0ac2f032bc4585388d393ab605ad6af615267611aeacb9c63493859b8bc202",
    "git_blob_sha1": "3648333e4897ac29f6e957c84c0d4243a3a9e816",
    "mode": "100644"
  },
  "PUBLIC_TYPES.json": {
    "bytes": 10104,
    "sha256": "7afba17369562b0dca3a1ba780c9c5b29a95dcb82e172fd46cc389f2dc37a3f5",
    "git_blob_sha1": "23adeb523f4ec2ac6f154417e83eb5230877b792",
    "mode": "100644"
  },
  "ROOT_SCOPE.json": {
    "bytes": 2171,
    "sha256": "01f063f62810636e2a671b1fe1b169adefbf7cdafae73343afd08068fb8dbe9c",
    "git_blob_sha1": "e5e507f7a9a01257b15a9cfa43f78a4457b7b6c1",
    "mode": "100644"
  },
  "SYMBOLIC_PROOF.md": {
    "bytes": 2380,
    "sha256": "bc6c4881de6f8eded6ee483e5709e5051201bca5536d86845d13e7335114fdd6",
    "git_blob_sha1": "b572102c009e9e2a3971091c6a5b008f8e04b083",
    "mode": "100644"
  },
  "prior/qfour/API_BINDINGS.json": {
    "bytes": 34083,
    "sha256": "463c3be144f95939d893035cc92ef5d44c3b59954b5411ec127666c638038371",
    "git_blob_sha1": "fe40dadd41fac0baf5a0f0604381cf9690fc615c",
    "mode": "100644"
  },
  "prior/qfour/AUTHORING_HISTORY.json": {
    "bytes": 3867,
    "sha256": "825448d5a8c597bcabcb3bb949a618d48584140205a9fbfb5d75b411dc7bbd22",
    "git_blob_sha1": "a8b7362b3a9866ad402580d154ba0a02248371d7",
    "mode": "100644"
  },
  "prior/qfour/AUTHOR_CHECKER_HISTORY.json": {
    "bytes": 85787,
    "sha256": "59c171723067dbbf7d135b93ef081e12b2460f2d6a1a239d70af6514a4a4091d",
    "git_blob_sha1": "ecbacac6e697416b45aba47dc9faa3229932405d",
    "mode": "100644"
  },
  "prior/qfour/AUTHOR_DATA_CHECKER.js": {
    "bytes": 20408,
    "sha256": "5d0eb62a7db0a1a2b967e50f48c7dcd519ea68a3f57bb6dbe9c22cdaac1a1eec",
    "git_blob_sha1": "944c185b23ed029b49c58d8781af05e0ef3ea4fb",
    "mode": "100644"
  },
  "prior/qfour/AUTHOR_DATA_CHECKS.json": {
    "bytes": 66694,
    "sha256": "3f0f1f073b6ade5cedb161596f753f059bace0163ea1aadcfd37cc06866969e9",
    "git_blob_sha1": "b16ee81e8bcfaa31fe1326ddae15cb0cba0aa9f5",
    "mode": "100644"
  },
  "prior/qfour/AUTHOR_OBSERVATIONS.json": {
    "bytes": 1041,
    "sha256": "da6dc11655a4f0d3d6be2dac7d5517fcd133917b2101a27f6428e8967de87f20",
    "git_blob_sha1": "c94ab96f77b5e64f5fa9001ee54df1cd0ef86d6d",
    "mode": "100644"
  },
  "prior/qfour/EARLY_SOURCE_READBACK.json": {
    "bytes": 2340,
    "sha256": "b8f1e17e429a2ca8fc0083f26d160a21b738dd3bef6cc31badd9e95c4b6697c8",
    "git_blob_sha1": "5ed720bee8f28dea5c3d27a1feffc7d23a5b46f7",
    "mode": "100644"
  },
  "prior/qfour/EXACT_SOURCE_CLOSURE.json": {
    "bytes": 27209,
    "sha256": "e4b4b4143dfe1d1bfa8fd9cbbf2b4c1063905367d725dd8853dcf2f15c1c5cdc",
    "git_blob_sha1": "43111bb782e61f7ea6f768eb1e66325964a21d5c",
    "mode": "100644"
  },
  "prior/qfour/FINAL_STATUS.json": {
    "bytes": 2631,
    "sha256": "692d1521cb6222de1d6b1e21b39cb5d828e22d2484e07b23376e2f2f35748fa4",
    "git_blob_sha1": "bd98616d3184b0b14951cc1b7130c640756450ef",
    "mode": "100644"
  },
  "prior/qfour/INPUT_BINDINGS.json": {
    "bytes": 235513,
    "sha256": "94d22fde15adf162eb30338307054fad0a1016277c8404f5b88522083daf401c",
    "git_blob_sha1": "a18448674926e8e8f39989111688893e2b54c152",
    "mode": "100644"
  },
  "prior/qfour/PRIOR_PACKET_BINDINGS.json": {
    "bytes": 18509,
    "sha256": "2bbdd3653cd9a47b5a2a319c359ab76418fb245c8e43769aca96d41ac044fbdc",
    "git_blob_sha1": "9a381a56c858533ecba357a5fd60296701d5c6a4",
    "mode": "100644"
  },
  "prior/qfour/PUBLIC_TYPES.json": {
    "bytes": 9300,
    "sha256": "d1ef42d85bea88198ac8e3e59bd466a13f4967397fba25de8fa88372e2eb2f43",
    "git_blob_sha1": "e4df1a17d103ddf7cfc4b0a4158327019205a0e6",
    "mode": "100644"
  },
  "prior/qfour/README.md": {
    "bytes": 952,
    "sha256": "ca3bd7f15e57705caabd4a2e601cae5b4aad5b505cb941deb53ff8ce5edff042",
    "git_blob_sha1": "068d5249ab7098f975e4cdf492876ecf50e82fae",
    "mode": "100644"
  },
  "prior/qfour/READ_PROVENANCE.json": {
    "bytes": 6707,
    "sha256": "85325bfbba238c4f3bf0a4cc7c7021f93a482252e41eac0da557763e463cabe1",
    "git_blob_sha1": "850d02f63f140d0f7cc197bee605712c23d605de",
    "mode": "100644"
  },
  "prior/qfour/ROOT_SCOPE.json": {
    "bytes": 2457,
    "sha256": "3e41fcafd894d224802abee089772b1acab86560405a0359dc1f177d34741fa1",
    "git_blob_sha1": "8f10164ec93aaecb2eb5e16f7f6e7e27d9084a5e",
    "mode": "100644"
  },
  "prior/qfour/SOURCE_MANIFEST.json": {
    "bytes": 11327,
    "sha256": "5b9402fd381d3f59e596560817d4d2da94077327b3ce67bf1903371f0bbc207c",
    "git_blob_sha1": "c78d8537c80663d10e84d3d26f607b6ed330667a",
    "mode": "100644"
  },
  "prior/qfour/SOURCE_REUSE.json": {
    "bytes": 7226,
    "sha256": "9c2c1e382e82f2176efa0c6893d643e0aa862aa09f2b628b643b0d0951131e2a",
    "git_blob_sha1": "edf871fb4eadcbb779e4abf333df9d444cb594bf",
    "mode": "100644"
  },
  "prior/qfour/SYMBOLIC_PROOF.md": {
    "bytes": 2044,
    "sha256": "2cafd126a48514a745caf50ade96a668df3f868b787734de385b53156b2cbe5b",
    "git_blob_sha1": "6d5465b4e45fd478019a2465d832a165385daa4a",
    "mode": "100644"
  },
  "prior/qfour/TYPE_DELTA.json": {
    "bytes": 9503,
    "sha256": "6f8dba2563b863f380f742cae2d539160383b941870e28a57751e213bd888251",
    "git_blob_sha1": "e19a968a4e4eefa88a7c37fcb1ba73192cda3d1d",
    "mode": "100644"
  },
  "prior/qfour/authority/ELEVENTH33_NATIVE_ACCEPTANCE.json": {
    "bytes": 14029,
    "sha256": "814b91a08e8ad60507b6e6a6535f28ffec32803d9bd68eb2191cac00a0f35aad",
    "git_blob_sha1": "9b3397ced89b2f051cbd9ae8b7343650db393c28",
    "mode": "100644"
  },
  "prior/qfour/authority/NINETEEN_INDEPENDENT_BINDINGS.json": {
    "bytes": 133322,
    "sha256": "e0daca98810b77526243e73da9f1e223033de18fc7157f169e433bd6a02b2362",
    "git_blob_sha1": "ea21d7bb01fd34a86d3770ea340368d4779a5cc9",
    "mode": "100644"
  },
  "prior/qfour/authority/NINETEEN_INDEPENDENT_SOURCE_REVIEW.json": {
    "bytes": 22702,
    "sha256": "9ac7be7dd695fad0e3eecc39275216edb66f719c4214b84e466a00a369406b0c",
    "git_blob_sha1": "2a54048ffe648292c1c2525aa1be4e9f562275e3",
    "mode": "100644"
  },
  "prior/qfour/authority/NINETEEN_PACKET_MANIFEST.json": {
    "bytes": 6698,
    "sha256": "7df380be0153563348a7bf47e6fbdaa607646a8ebb12d412da69b80e3a06c357",
    "git_blob_sha1": "f8667742120b344428d69bb99e6c9d6b3f57547d",
    "mode": "100644"
  },
  "prior/qfour/authority/TWENTY_INDEPENDENT_BINDINGS.json": {
    "bytes": 197269,
    "sha256": "72cbbe0803fd082906d0dd81e5f2988dbc258404aaa6ffac1692d2f6b7357fc9",
    "git_blob_sha1": "c5970ed616cddd266745f9d78f57d5f2f32985de",
    "mode": "100644"
  },
  "prior/qfour/authority/TWENTY_INDEPENDENT_SOURCE_REVIEW.json": {
    "bytes": 22390,
    "sha256": "9388cd2b5ec544285dfbab1b9a25411ce78e3fddcff8ec1bdedfd3d6ececf932",
    "git_blob_sha1": "c8637f644d62513abda76f9aaea12e13ae0e1d7a",
    "mode": "100644"
  },
  "prior/qfour/draft/FullTypeAudit.lean.txt": {
    "bytes": 3477,
    "sha256": "52751b18122bd244f29a8b5f8f1ea1cbd9eb70a05b94ffb848385ee039b54432",
    "git_blob_sha1": "df7319b68a4671554078c06c82c7827c3e490a40",
    "mode": "100644"
  },
  "prior/qfour/draft/OuterElevenTenEightSeventeenQFourTwelfthSupport.lean.txt": {
    "bytes": 41003,
    "sha256": "dc116818a0b6c3b8343ef240fc5919b58aa80b4380049a098c610e7fba33c9f2",
    "git_blob_sha1": "a1739fc77673d86ede97c77cfb0b68dc88405e64",
    "mode": "100644"
  },
  "prior/qfour/prior/NINETEEN_INPUT_BINDINGS.json": {
    "bytes": 232091,
    "sha256": "c3eb0e23d4a0ce5a3f4989e7185c4f689fc2ef3c8a51c3a82c2f0637b7bf75c8",
    "git_blob_sha1": "685877ce5f314422a2194fb1341c64c24344cb04",
    "mode": "100644"
  },
  "prior/qfour/prior/NINETEEN_SOURCE_CLOSURE.json": {
    "bytes": 23437,
    "sha256": "d32c02f6c4ae6324ded1903023ccd05b457d2670fe655e825f89aa7f8c233483",
    "git_blob_sha1": "7fedcb2ed20ae21e95db9751dba6e9ba2702e96c",
    "mode": "100644"
  },
  "prior/qfour/reference/NINETEEN_FULL_TYPE_AUDIT.lean.txt": {
    "bytes": 2999,
    "sha256": "d352c44b71d5231c8b2ea2de7d2df8e9dfcd492c3a9fb04e5c24c89efa0865a0",
    "git_blob_sha1": "847505109e93671ec5c7bf1330314337ff0f9092",
    "mode": "100644"
  },
  "prior/qfour/reference/NINETEEN_SOURCE.lean.txt": {
    "bytes": 11105,
    "sha256": "0b6943af7d6aad3b8133a9443adad35d8677ef0dfc79910cc594e3b25c41d7ff",
    "git_blob_sha1": "5750b2ae9d3e2281339db8332c33d3a665598043",
    "mode": "100644"
  },
  "prior/qfour/reference/NatBasic.lean.txt": {
    "bytes": 47148,
    "sha256": "a2700ef4b2531a0ba323fe593f2882ba42f7b8c1a393d43add86836c15c59a20",
    "git_blob_sha1": "fe519d6077d7aba9089af05a9b0eda43005e1f1f",
    "mode": "100644"
  },
  "prior/qfour/reference/TWENTY_FULL_TYPE_AUDIT.lean.txt": {
    "bytes": 3010,
    "sha256": "b0a4d8e444e311fec0bb1d65af7772c782976233f4506a5cc83605990274bd5c",
    "git_blob_sha1": "6a3cec17e77e1c4ee0180733c81038df2474581b",
    "mode": "100644"
  },
  "prior/qfour/reference/TWENTY_SOURCE.lean.txt": {
    "bytes": 33079,
    "sha256": "9c2e71f184dfebad40e1b42051474efe2518bbd9bd2395825edae98742ce6a7c",
    "git_blob_sha1": "c9be094bffe5bd80ca2a2738b117a1385624bdce",
    "mode": "100644"
  },
  "prior/qfour/reference/api/Eight17.lean.txt": {
    "bytes": 30283,
    "sha256": "c300ec07ffad83465fe320d03a35bb9432dea464323010478e777de3947cd6fb",
    "git_blob_sha1": "6faa914b5886340e7390a7a156b2964143ee5b52",
    "mode": "100644"
  },
  "prior/qfour/reference/api/EightContinuation.lean.txt": {
    "bytes": 55065,
    "sha256": "e33b2d7d4cdda96b29498a681d1adcdbc92109eb3e8e51d712e18037ada71081",
    "git_blob_sha1": "a7fa8ba09b94141093d355f7398e336c016af754",
    "mode": "100644"
  },
  "prior/qfour/reference/api/Foundation.lean.txt": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob_sha1": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "mode": "100644"
  },
  "prior/qfour/reference/api/OuterElevenSupport.lean.txt": {
    "bytes": 10551,
    "sha256": "5b3fce97f0485b9d0671730e112a797849a8d173bfbb0bb7f336141b44171b9f",
    "git_blob_sha1": "43ff575884599b80f003ea4a2bb0412d2df5c6fd",
    "mode": "100644"
  },
  "prior/qfour/reference/api/Profiles.lean.txt": {
    "bytes": 8069,
    "sha256": "b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52",
    "git_blob_sha1": "f9cedf58d7cd1875faebee56400506157d48dd77",
    "mode": "100644"
  },
  "prior/qfour/reference/core/ListLemmas.lean.txt": {
    "bytes": 148264,
    "sha256": "2c527a7b8bae9c624deda318fa2074f7713cf634fbc5dcb1f43e66a4958ed7fc",
    "git_blob_sha1": "371fb0c02c2ffd8a52ac5eeba17a4f1a40ed32de",
    "mode": "100644"
  },
  "prior/qfour/reference/core/Prelude.lean.txt": {
    "bytes": 206229,
    "sha256": "8a8aa790a4be65e5c8987b7d87eab3102af62ad812cc341c1b452341f740cd5c",
    "git_blob_sha1": "1ec8c437524df1895fb9df8b53964409934d987a",
    "mode": "100644"
  },
  "prior/qfour/reference/core/SimpLemmas.lean.txt": {
    "bytes": 17555,
    "sha256": "03ae535461d92c3bc9837d3d54b49ce7f7e8237003fb45873ca3c2aae0835833",
    "git_blob_sha1": "089559d63bbe32abd5a6c279df539557ab39cbc1",
    "mode": "100644"
  },
  "authority/qfour_review/INDEPENDENT_DATA_CHECKER.js": {
    "bytes": 23801,
    "sha256": "e831215faf8ecb8a2d6cdf55daa6ff0e93ee0935f734cca7211a7403cfaa97a2",
    "git_blob_sha1": "86488d27a119cad727ae33104499269781364717",
    "mode": "100644"
  },
  "authority/qfour_review/INDEPENDENT_CHECKER_INPUTS.json": {
    "bytes": 216793,
    "sha256": "2b50747acc5e79c30c29b4410f10c4b25e3869df1f2e70f205a1392ff7aac025",
    "git_blob_sha1": "9b3d4044bc37a3204014c07be17cadd10559dd6d",
    "mode": "100644"
  },
  "authority/qfour_review/INDEPENDENT_BINDINGS.json": {
    "bytes": 369346,
    "sha256": "79ce6a1a3876de1c58fd365de76ad5e1c53ccffc38ab8bde131cbbd6e8e0cbf7",
    "git_blob_sha1": "6dac5223147031dd46087019e8d452df0a906c7c",
    "mode": "100644"
  },
  "authority/qfour_review/INDEPENDENT_MATHEMATICAL_REVIEW.md": {
    "bytes": 7969,
    "sha256": "eaea35b11c8e79cd0aa104c8f52196f51a00094e122191a0a9f9b3a626a52005",
    "git_blob_sha1": "177efdcfb98bf11d799090150e50fb33b463d1fe",
    "mode": "100644"
  },
  "authority/qfour_review/INDEPENDENT_REVIEW_PREPARATION_HISTORY.json": {
    "bytes": 2128,
    "sha256": "d58e71f8c64f9cd31e2a6fbaa701fe3f1ba2ed37bd1f6dce3df7cbf780407546",
    "git_blob_sha1": "1152c3a941e351c3ff3f3876dd5e19dc2e598a18",
    "mode": "100644"
  },
  "authority/qfour_review/INDEPENDENT_SOURCE_REVIEW.json": {
    "bytes": 34335,
    "sha256": "29b8937c788423a3da0f68569baf31217699f77d495024e70304ca2fb2e64926",
    "git_blob_sha1": "26d535992d09ae20f2cbab323e57736beb1e8c27",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/Basic.lean.txt": {
    "bytes": 5606,
    "sha256": "8bfd3e28e997b176a6c9a9d0a07db6591beab28f74b6d304f1f1781c94182e2f",
    "git_blob_sha1": "b790817033e49fc44fb7792bc4dd4ca79a786bcd",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/Incoming1000Prefix.lean.txt": {
    "bytes": 8845,
    "sha256": "70a022667626c72f6fac96074174d965d0fcfa82275a873232afd97b2583406d",
    "git_blob_sha1": "843046812cf038354ca3f6adf77e3bf4e018ae41",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/Incoming1711FourthLower.lean.txt": {
    "bytes": 6412,
    "sha256": "dd60cc16332ac141682135a91b07b5fec54b09d628194e785ef52c57381d1f93",
    "git_blob_sha1": "835fb98b139e21d2d15f56332a318f39a0176b5f",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/IncomingPredecessorPrefix.lean.txt": {
    "bytes": 5463,
    "sha256": "f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6",
    "git_blob_sha1": "da4e44e0784cee191f3532ed0841b2ef1db8c950",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenActual196Residual.lean.txt": {
    "bytes": 6370,
    "sha256": "93bfb45094daaa465190f2cb87feaa0be6950e0de4f631fb6271968134ff0683",
    "git_blob_sha1": "bdd6ceb427c1b36609d9098b6b233ee08459ed45",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenConsequence.lean.txt": {
    "bytes": 6139,
    "sha256": "834e196c63a499a93ccebec457ec979ea513b2c0e61d40e484e8d6b5ccd330f7",
    "git_blob_sha1": "01987cd1474b0fbe6849a6f28116e9f945e69ee3",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenForwardPrefix.lean.txt": {
    "bytes": 9834,
    "sha256": "54a6ae95edaf06d81fc083d47407624164df94f0e8a538e101e301e7784f9c05",
    "git_blob_sha1": "d25323f1ca612477e054089809a8e06f121ec7c7",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenHistory.lean.txt": {
    "bytes": 4580,
    "sha256": "c6ba2745a7748a8a4ad45f63d687cc07093588f18b844e7982519622a906efbc",
    "git_blob_sha1": "ecea0c88086768d1d10f1236c26112c2f41cda3b",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenResidualComposition.lean.txt": {
    "bytes": 10728,
    "sha256": "977887b2a646fb0497e261b9c2d5fef43797ae4894b80d1a8c63d1dbd4b660f5",
    "git_blob_sha1": "d5f93386acb2c6b94398f54258d0be9cf6cfe7d8",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenScalarSupport.lean.txt": {
    "bytes": 4265,
    "sha256": "9a9a5b9b0848738596b0e28474b33c4afbf52224afae65bbf02424f4489663fa",
    "git_blob_sha1": "f6745361f08bc78d53231d112426ad2567d40df6",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenSecondThree.lean.txt": {
    "bytes": 4996,
    "sha256": "f67886b88a1e5687ed8422ea9731c840a6f8a5542a64793c50832887ee792f78",
    "git_blob_sha1": "4851c7bd26c2ebde0af77da9172928db7f5ef752",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenSupport.lean.txt": {
    "bytes": 10551,
    "sha256": "5b3fce97f0485b9d0671730e112a797849a8d173bfbb0bb7f336141b44171b9f",
    "git_blob_sha1": "43ff575884599b80f003ea4a2bb0412d2df5c6fd",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenFifthUpper.lean.txt": {
    "bytes": 28769,
    "sha256": "d00ebdacfa8b8ce1c082c71ac2c75a9fd4992bfc9b266ffc52043bf6e9c4dc77",
    "git_blob_sha1": "903c25a33f3739f36de7b61e141d320fe9671c05",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenNinthCarryBoundary.lean.txt": {
    "bytes": 44221,
    "sha256": "4cd6bd2ff11f208e7d81323b013fb6ee3b186314f10d2ac5f2319acb4afb8e35",
    "git_blob_sha1": "5bc6a21f8ae02e48bec4bb37902ffd051ed8c912",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenNinthSixth.lean.txt": {
    "bytes": 38166,
    "sha256": "d216a0bec7c1d85e5cc99f511846f69d7e222064c1e020f3a7d8951150274d54",
    "git_blob_sha1": "5f7b0e04a83ee3054e42fdf3c6d80dc7c326c181",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenThirdColumn.lean.txt": {
    "bytes": 2073,
    "sha256": "6f9179eaed78777d76e4ecbdeaceef307dd035160926a08f9765b21d476f7139",
    "git_blob_sha1": "cde10ab13769b30d8fb86d703be5d52df7709b2c",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTrace27FourthProjection.lean.txt": {
    "bytes": 7703,
    "sha256": "1f15e051c7d2021718fb6ed7c1c7420c0e2976a0b19aafd662df7f34e8481883",
    "git_blob_sha1": "9426be01cfbf0baf7ae974456617743dc74610ef",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTrace27FourthScalar.lean.txt": {
    "bytes": 1744,
    "sha256": "fc6586b0a75efa2fa47c0e666d6a15252f1682c02c7774bb4c73e8b7b679b77c",
    "git_blob_sha1": "ef985ea3c7bda16a244736e4be8e95c2e46c122c",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTrace36.lean.txt": {
    "bytes": 2743,
    "sha256": "eb9a7e87253c374e9f4a1a59e7f2f2cb3918d7ae8c98a45957cdae14ae3cb4ca",
    "git_blob_sha1": "856942dd2216b5c87b787992964bf46c1869ede5",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenZeroElevenExclusion.lean.txt": {
    "bytes": 6897,
    "sha256": "17036e524daa445d14b487c6b0226ce3ffa1c7629d53ee9b18a8b1f5180a38f7",
    "git_blob_sha1": "7b5201c4f846a34cd1275d3854ea882ea6de167c",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenZeroElevenScalar.lean.txt": {
    "bytes": 2832,
    "sha256": "a91919c9f8d53f35443cf3435cbb25b7138a845c0c67d46559a1d9ab9e5c9f7a",
    "git_blob_sha1": "715211c7f0c5ce057db960f2c24f1b6ecdc0969d",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenZeroThird.lean.txt": {
    "bytes": 2051,
    "sha256": "05cbacc0ed9817cfebde61362a2f9c45c19b0045f623722bea16bf02d3fcab9f",
    "git_blob_sha1": "f875828a99dd367a324d7fd7cb6b8a96ffc0a1b1",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenZeroThirdProjection.lean.txt": {
    "bytes": 12258,
    "sha256": "7599dbf48d06676040efbabdf5f5007fbf1cab932bfb9cf8afd7df41d95ebda7",
    "git_blob_sha1": "d8269092ab43cef71bfa64e9d388a4c5862cb33e",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/Profiles.lean.txt": {
    "bytes": 8069,
    "sha256": "b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52",
    "git_blob_sha1": "f9cedf58d7cd1875faebee56400506157d48dd77",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/SuccessorPrefix1716.lean.txt": {
    "bytes": 6320,
    "sha256": "e853a603b030a2844dd355ead1f9249b816597d582bd2b69d8c8f98ff1932711",
    "git_blob_sha1": "5a4ba21d25609e4cad9c135c285dd3c8df2d2502",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/OuterOne17159Fifth.lean.txt": {
    "bytes": 12360,
    "sha256": "f6755eeb695246b82f1f1f4f13d0d8e24dd289a70c998cc2998d6d634eabf7cb",
    "git_blob_sha1": "3d89047e29e184408e0694f43151779ea803f803",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/OuterOneExtremal.lean.txt": {
    "bytes": 8849,
    "sha256": "ef84a610cc70a67a4f0748c0adea57b5aa84e3c6ed91091180a835c56f982ccc",
    "git_blob_sha1": "ef759308b0f193773e3698a457b522afba2d6236",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/OuterOneSupport.lean.txt": {
    "bytes": 6638,
    "sha256": "f335cfa1484f25fec2423bea2e6e7814a1928a885ad43a283dddbc9596ed2d78",
    "git_blob_sha1": "5194e8754abffb09a274559ab02942265f56cd1b",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/OuterOneSupportScalar.lean.txt": {
    "bytes": 2668,
    "sha256": "7f4a9f43714ce0559a52fadf97b80ae7f2726d43b4b5949abc3be4c64b70eb13",
    "git_blob_sha1": "23e604f4a33e505e6b4e8f45acfcf023af2e8ad8",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/OuterOneSupportWitness.lean.txt": {
    "bytes": 6565,
    "sha256": "9718b4f0fe8902ab627ce45c5b7c05d982ff0ecca1eac20be0de409a327d0310",
    "git_blob_sha1": "6bf91886ee7c5809c1341334c59a09a28c6df9f2",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/Prefix10618Ancestry.lean.txt": {
    "bytes": 19823,
    "sha256": "8282aa20db14d1256aef6adb47c2217f6827e5703a39aa76322eecaab5e7232c",
    "git_blob_sha1": "c3a874dc01de865fb6292d4c44a054922f72e556",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/Prefix10690Ancestry.lean.txt": {
    "bytes": 20539,
    "sha256": "31a094327e6f273e8fdd18658eb0c354c996fe8d087be50dbfbcb703f39552dc",
    "git_blob_sha1": "43ffba3a9600612fd5fea5c973bcdac6960c4bbd",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/Prefix17159AfterFive.lean.txt": {
    "bytes": 6820,
    "sha256": "888de721e1b42a122390bcbf35c1b9e443cfea4175601c4effca5a4f040a2044",
    "git_blob_sha1": "8aec09d90779fb547809bebd0c2d7b825fd299ec",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/Prefix17159RemainingAncestry.lean.txt": {
    "bytes": 26344,
    "sha256": "1185ea8bb4a0fe8b2bf3ed59adb7fea0fb51a03e0f8c6e9140ea9d5e06ada4c0",
    "git_blob_sha1": "89ac6c1dcb6d1de8f793c2351d5a8304979a1afb",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/Prefix1715SamePredecessor.lean.txt": {
    "bytes": 11631,
    "sha256": "49790b772b1ca8d91199d9e54571e2fb88f80a0ddfb826cf5cbc93ea4605d357",
    "git_blob_sha1": "246e3e273136e100ffa6c3b0b37fa8b323e68fd0",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Direct196Nongrowth/TenFifthSamePredecessors.lean.txt": {
    "bytes": 22079,
    "sha256": "b57d64ce2e34626fe66f8ded4dc1c6a261376a05f2847fac05fe7a30794a3ccd",
    "git_blob_sha1": "bdb52903fa8bda48f277c5d4b7451b0c68bee0bc",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Drafts/Agent3PrefixContraction/PathCounts.lean.txt": {
    "bytes": 6345,
    "sha256": "097bca055334f0e4e9f787dd6d4830347a5c53250e06a1ed06a2d1ebaa981919",
    "git_blob_sha1": "c78a085954024374a280d0208e5cbdfc90294ff8",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Drafts/Agent3TwoHistory/InverseFibers.lean.txt": {
    "bytes": 8676,
    "sha256": "64f4fa5df54d9365b1b3706eceeab3d3f358eb1040a95e3057ac4d9f82806b70",
    "git_blob_sha1": "cade8ace6359fe8246a29ec781859e3a39b00e11",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Drafts/Agent3TwoHistory/WordBridge.lean.txt": {
    "bytes": 6648,
    "sha256": "1401131cf20bc9edf05af6f28f32fa3dcc83e17bf7660b3a403a8be184ac8659",
    "git_blob_sha1": "ffee0ee11a31bd7dd5535b4aa836bf65f2e70e60",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean.txt": {
    "bytes": 11637,
    "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
    "git_blob_sha1": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Foundations/LychrelDigitSums.lean.txt": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob_sha1": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenNinthEightContinuation.lean.txt": {
    "bytes": 55065,
    "sha256": "e33b2d7d4cdda96b29498a681d1adcdbc92109eb3e8e51d712e18037ada71081",
    "git_blob_sha1": "a7fa8ba09b94141093d355f7398e336c016af754",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineSeventeen.lean.txt": {
    "bytes": 30283,
    "sha256": "c300ec07ffad83465fe320d03a35bb9432dea464323010478e777de3947cd6fb",
    "git_blob_sha1": "6faa914b5886340e7390a7a156b2964143ee5b52",
    "mode": "100644"
  },
  "reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenEleventhSupport.lean.txt": {
    "bytes": 32024,
    "sha256": "47864e415e128a6c41086f6c5785e248bb50a9e131e0046924e5174f3fa93c53",
    "git_blob_sha1": "c2703bc8b91b05116aa153d34f95c40fefe228f8",
    "mode": "100644"
  },
  "INPUT_BINDINGS.json": {
    "bytes": 239443,
    "sha256": "e66d47675d1aa2144d4fb9b41311e34a880704799b566ed2bc6fb82fefefd0b8",
    "git_blob_sha1": "13083fb83b33d5bb83f6853bd30ba41e35fe9e8b",
    "mode": "100644"
  },
  "EXACT_SOURCE_CLOSURE.json": {
    "bytes": 291147,
    "sha256": "be06ecd30794a4821a13d5dad4f4ff1f6d127606f6f2bd331fe1eb3d909b1e16",
    "git_blob_sha1": "d0f9b4ac671c591f1c6a5de945b7f6b00ff0a303",
    "mode": "100644"
  },
  "INPUT_MANIFEST_DELTA.json": {
    "bytes": 23176,
    "sha256": "bf8d3e15c7f0f3b49a70fcf959e470c82680dc950933a1a48c6b75a1e30bde4a",
    "git_blob_sha1": "1879f2298431fedbde91740b7e133c2d9d8cf84d",
    "mode": "100644"
  },
  "PRIOR_QFOUR_BINDINGS.json": {
    "bytes": 28058,
    "sha256": "7316dd6ed8eb4441620bbdf2e62a2aab98bd4da3680e1d3dcdeeab06de7c6340",
    "git_blob_sha1": "05f003094b6b600e16ef28a8a82943337b27ade1",
    "mode": "100644"
  },
  "READ_PROVENANCE.json": {
    "bytes": 335314,
    "sha256": "841e114981c67cd4cb1e883b4313f1278354cdcbbdf0a14edebf3418d058b9eb",
    "git_blob_sha1": "7ba42010360fbb47df2495b3fe034b123a3b3bb1",
    "mode": "100644"
  },
  "CLAIM_SNAPSHOT.json": {
    "bytes": 685,
    "sha256": "784f306735c0c7314787df2a875e387c7526ca2344b7fc641739af9a68356449",
    "git_blob_sha1": "3db44ad19a95532d185f907ebf786e755ab90b5f",
    "mode": "100644"
  },
  "API_BINDINGS.json": {
    "bytes": 56107,
    "sha256": "20f1d43b9d3677ca4919265a36bf2d217ba14f17dcdb8e02bad0c06ccaca356c",
    "git_blob_sha1": "b076d58434030530437dc6c3c641a37e8b452ca5",
    "mode": "100644"
  },
  "SOURCE_COMPOSITION.json": {
    "bytes": 34771,
    "sha256": "8d67e2fe96ee85f7b2e9a74939f85dd07467a405fd9577c32b4dbfeb5faa2000",
    "git_blob_sha1": "84ab656dfa4d3a03dc1b486276a087e1c975ad06",
    "mode": "100644"
  },
  "TYPE_DELTA.json": {
    "bytes": 12394,
    "sha256": "4e0d3d83515b9160079c76790faf687ccdcc1a00a9196b71c2c888c9d9dc7efd",
    "git_blob_sha1": "c59c062d460af5b58c7450b1aaad3e102913ff1a",
    "mode": "100644"
  },
  "SAME_HISTORY_BINDINGS.json": {
    "bytes": 3263,
    "sha256": "974ef835063401d88edcdcf6d8abd2dde770013d941e0e150b2c33113c8bf966",
    "git_blob_sha1": "659488cc7a45c8cec940a7db01773dd1fdb8e135",
    "mode": "100644"
  },
  "AUTHORING_HISTORY.json": {
    "bytes": 2869,
    "sha256": "9357b44f385585ee8f523e74700fc552a883803bc0c2725dac98a4989eb98030",
    "git_blob_sha1": "9d8fe60c964b5fbca919bdf201c4c0687343a125",
    "mode": "100644"
  },
  "FINAL_STATUS.json": {
    "bytes": 2168,
    "sha256": "db0bb87de9e21ed86170cd0e23f0a8c3a84c6106a02f1531b0c3120ea0d4c4b2",
    "git_blob_sha1": "ec952df311b40bcdc15eade2d58661338e41dc71",
    "mode": "100644"
  },
  "README.md": {
    "bytes": 1731,
    "sha256": "7370e1b42162ec1a654537f979da409933a35186c9f3fdee9500a764cbf5ad9c",
    "git_blob_sha1": "213626495bf3e951244424886bd4024cfc5dd63a",
    "mode": "100644"
  },
  "history/AUTHOR_DATA_CHECKER_v1.js": {
    "bytes": 43689,
    "sha256": "e802fe3c9f175435b11e81366e7de3a6a28a8a1c27478654f80393b5397757da",
    "git_blob_sha1": "3fd49289d0d097c23db8d37abda1ade8fc663e1b",
    "mode": "100644"
  },
  "history/AUTHOR_DATA_CHECKS_v1.json": {
    "bytes": 123364,
    "sha256": "3adfb27b776557ac89ee4783629adcdabf22428629d431abca06aee59ee11e79",
    "git_blob_sha1": "83fc609cf30b6f74a4d7f2e4e99f88d992bb0a08",
    "mode": "100644"
  },
  "AUTHOR_CHECKER_HISTORY.json": {
    "bytes": 2090,
    "sha256": "4a7543118943dc72410898ab4706712eb4381353358912f2857db2a8971dc824",
    "git_blob_sha1": "16ed2d849cd2e56f6d2e3d686587a61f4a44d736",
    "mode": "100644"
  }
};

function verifyPacket(files) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(id,passed,detail)=>{checks.push({id,passed:!!passed,...(detail===undefined?{}:{detail})});};
  const obj=p=>JSON.parse(files[p]);
  const source=files["draft/OuterElevenTenEightSeventeenQOneTwoSupport.lean.txt"];
  const audit=files["draft/FullTypeAudit.lean.txt"];
  for(const [p,e] of Object.entries(EXPECTED)){
    ck("whole-body-present:"+p,typeof files[p]==="string");
    if(typeof files[p]==="string"){
      const a=fingerprint(files[p]);
      ck("whole-body-bytes:"+p,a.bytes===e.bytes);
      ck("whole-body-sha256:"+p,a.sha256===e.sha256);
      ck("whole-body-git:"+p,a.git_blob_sha1===e.git_blob_sha1);
    }
  }
  const I=obj("INPUT_BINDINGS.json"),oldI=obj("prior/qfour/INPUT_BINDINGS.json");
  for(const k of ["inputs","providers","runtime","accepted_roots","accepted_input_count","project_prefixes","standard_imports","old_source_compilations","old_replays","canonical_key_updates","enabled"]){
    ck("original-authority-field:"+k,eq(I[k],oldI[k]));
  }
  ck("exact-44-input-count",I.inputs.length===44&&I.accepted_input_count===44);
  ck("exact-three-pending-count",I.pending_dependencies.length===3&&I.pending_input_count===3);
  ck("original-two-pending-records-exact",eq(I.pending_dependencies.slice(0,2),oldI.pending_dependencies));
  for(const r of I.pending_dependencies){
    ck("pending-no-object:"+r.module,r.object===null);
    ck("pending-no-acceptance:"+r.module,r.native_acceptance===null);
    ck("pending-null-trace:"+r.module,r.trace===null);
    ck("pending-null-key:"+r.module,r.canonical_replay_key===null);
  }
  const manifestDelta=obj("INPUT_MANIFEST_DELTA.json"),inv=JSON.parse(JSON.stringify(I));
  for(const d of manifestDelta.changes){ck("manifest-forward:"+d.field,eq(I[d.field],d.after)&&eq(oldI[d.field],d.before));inv[d.field]=d.before;}
  ck("manifest-exact-whole-inverse",JSON.stringify(inv,null,2)+"\n"===files["prior/qfour/INPUT_BINDINGS.json"]);
  const C=obj("EXACT_SOURCE_CLOSURE.json"),graph={},sourceBodies={};
  for(const [m,r] of Object.entries(C.source_locations)){
    const b=files[r.file];sourceBodies[m]=b;
    ck("closure-body:"+m,typeof b==="string");
    const f=fingerprint(b);
    ck("closure-source-bytes:"+m,f.bytes===r.bytes);
    ck("closure-source-sha256:"+m,f.sha256===r.sha256);
    ck("closure-source-git:"+m,f.git_blob_sha1===r.git_blob_sha1);
    graph[m]=[...b.matchAll(/^import\s+([^\n\r]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/)).filter(x=>x&&!x.startsWith("--"));
    ck("literal-imports:"+m,eq(graph[m],C.graph[m]));
  }
  for(const r of I.inputs){
    const f=fingerprint(sourceBodies[r.module]);
    ck("accepted-source-bytes:"+r.module,f.bytes===r.source.bytes);
    ck("accepted-source-sha256:"+r.module,f.sha256===r.source.sha256);
    ck("accepted-imports:"+r.module,eq(graph[r.module],r.imports));
  }
  const nodes=Object.keys(graph),S=new Set(nodes),seen=new Set(),active=new Set(),order=[];
  function visit(m){if(active.has(m))throw Error("source graph cycle");if(seen.has(m))return;active.add(m);for(const d of graph[m]){if(S.has(d))visit(d);else ck("standard-edge:"+m+":"+d,d==="Std");}active.delete(m);seen.add(m);order.push(m);}
  visit(I.current_target.module);
  ck("48-source-nodes",nodes.length===48);
  ck("48-reachable-nodes",seen.size===48);
  ck("84-project-edges",Object.values(graph).flat().filter(x=>S.has(x)).length===84);
  ck("five-Std-edges",Object.values(graph).flat().filter(x=>!S.has(x)).length===5);
  ck("exact-topological-order",eq(order,C.topological_order));
  ck("one-direct-pending-QFour-import",eq(graph[I.current_target.module],I.direct_imports)&&I.direct_imports.length===1&&I.direct_imports[0].endsWith("QFourTwelfthSupport"));
  const types=obj("PUBLIC_TYPES.json"),oldTypes=obj("prior/qfour/PUBLIC_TYPES.json"),delta=obj("TYPE_DELTA.json");
  ck("original-public-telescope",types.public_telescope===oldTypes.public_telescope);
  ck("original-17-binders",(types.public_telescope.match(/\(\w+\s*:/g)||[]).length===17);
  ck("original-14-premises",types.original_premises===14&&oldTypes.original_premises===14);
  ck("original-five-implications",types.conclusion_implications===5&&oldTypes.conclusion_implications===5);
  const leaf=I.current_target.endpoint.split(".").pop(),theorem="theorem "+leaf;
  const start=source.indexOf(theorem)+theorem.length,end=source.indexOf(" := by",start);
  ck("full-source-public-type",source.slice(start,end)===types.literal_type);
  const ast=audit.indexOf("example")+7,aend=audit.indexOf(" :=",ast);
  ck("complete-literal-audit-type",audit.slice(ast,aend)===types.full_literal_type);
  ck("audit-current-import",audit.startsWith("import "+I.current_target.module+"\n"));
  ck("one-public-theorem",(source.match(/^theorem /gm)||[]).length===1);
  ck("no-sorry-admit-axiom-native-decide",!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(source+"\n"+audit));
  ck("no-new-typeclass-global-instance",!/^instance\s/m.test(source));
  ck("no-extra-width-or-witness-premise",types.new_public_width_or_witness_premises===0);
  ck("type-source-current",delta.new_source_type===types.literal_type);
  ck("type-audit-current",delta.new_literal_audit_type===types.full_literal_type);
  ck("type-source-prior",delta.old_source_type===oldTypes.literal_type);
  ck("type-audit-prior",delta.old_literal_audit_type===oldTypes.full_literal_type);
  for(const kind of ["source","audit"]){
    const cur=kind==="source"?delta.new_source_type:delta.new_literal_audit_type;
    const old=kind==="source"?delta.old_source_type:delta.old_literal_audit_type;
    const suff=kind==="source"?delta.source_suffix_added:delta.audit_suffix_added;
    const prefix=delta.unchanged_five_implication_prefix,cut=cur.indexOf(prefix)+prefix.length;
    ck("type-inverse:"+kind,cur.endsWith(suff)&&cur.slice(0,cut)+cur.slice(cut+1,cur.length-suff.length)===old);
  }
  const comp=obj("SOURCE_COMPOSITION.json"),accepted17=files["prior/qfour/reference/api/Eight17.lean.txt"];
  for(const c of comp.copied_private_declarations){
    ck("copy-old-whole:"+c.name,accepted17.includes(c.body));
    ck("copy-new-whole:"+c.name,source.includes(c.body));
    ck("copy-unique:"+c.name,source.indexOf(c.body)===source.lastIndexOf(c.body));
    const f=fingerprint(c.body);
    ck("copy-sha256:"+c.name,f.sha256===c.sha256&&f.bytes===c.bytes);
    ck("copy-old-byte-offset:"+c.name,utf8(accepted17.slice(0,accepted17.indexOf(c.body))).length===c.old_utf8_offset);
    ck("copy-new-byte-offset:"+c.name,utf8(source.slice(0,source.indexOf(c.body))).length===c.current_utf8_offset);
  }
  ck("eight-exact-private-copies",comp.copied_private_declarations.length===8);
  const decl=[...source.matchAll(/^(?:(private)\s+)?(theorem|def)\s+(\w+)/gm)].map(x=>({kind:x[2],name:x[3]}));
  ck("all-18-declarations",decl.length===18&&eq(decl,comp.declarations));
  ck("sixteen-theorems",decl.filter(x=>x.kind==="theorem").length===16);
  ck("two-definitions",decl.filter(x=>x.kind==="def").length===2);
  const api=obj("API_BINDINGS.json");
  for(const r of api.rows){
    const b=files[r.provider_file],at=b.indexOf(r.header),f=fingerprint(r.header);
    ck("api-header-present:"+r.name,at>=0);
    ck("api-header-offset:"+r.name,at>=0&&utf8(b.slice(0,at)).length===r.utf8_offset);
    ck("api-header-identity:"+r.name,f.sha256===r.sha256&&f.bytes===r.bytes);
    ck("api-provider-identity:"+r.name,fingerprint(b).sha256===r.provider_identity.sha256);
  }
  for(const r of api.definition_shapes){
    const b=files[r.provider_file],at=b.indexOf(r.body),f=fingerprint(r.body);
    ck("definition-body:"+r.name,at>=0);
    ck("definition-offset:"+r.name,at>=0&&utf8(b.slice(0,at)).length===r.utf8_offset);
    ck("definition-identity:"+r.name,f.sha256===r.sha256&&f.bytes===r.bytes);
  }
  for(const r of api.accepted_Nat_mod_eq_of_lt_usages){
    const b=files[r.source_file];
    ck("accepted-mod-api-use:"+r.module,b.includes(r.exact_context)&&b.includes("Nat.mod_eq_of_lt"));
    ck("accepted-mod-source-identity:"+r.module,fingerprint(b).sha256===r.source_identity.sha256);
  }
  function literalRows(b,name,arity){
    const st=b.indexOf("def "+name+" "),end=b.indexOf("\nprivate theorem",st);
    let text=b.slice(st,end<0?b.length:end);
    const next=/\n(?:def|theorem)\s/.exec(text.slice(4));if(next)text=text.slice(0,next.index+4);
    const matches=[...text.matchAll(/\((\d+(?:,\s*\d+)+)\)/g)].map(x=>x[1].split(",").map(s=>Number(s.trim())));
    return matches.filter(x=>x.length===arity);
  }
  const seventeen=literalRows(source,"seventeenRows",4);
  const nineteen=literalRows(files["prior/qfour/reference/NINETEEN_SOURCE.lean.txt"],"nineteenRows",4);
  const qfour=literalRows(files["prior/qfour/draft/OuterElevenTenEightSeventeenQFourTwelfthSupport.lean.txt"],"qFourTwelfthRows",6);
  ck("exact-seventeen-rows",seventeen.length===17&&eq(seventeen,types.literal_rows));
  ck("nineteen-has-19-rows",nineteen.length===19);
  ck("structural-filter-only",eq(nineteen.filter(x=>x[1]!==4),seventeen));
  ck("exact-two-removed",eq(nineteen.filter(x=>x[1]===4),[[17,4,5,0],[18,4,14,1]]));
  ck("all-survivors-Q1-or-Q2",seventeen.every(x=>x[1]===1||x[1]===2));
  ck("QFour-has-eight-rows",qfour.length===8);
  for(let j=0;j<qfour.length;j++)ck("literal-existing-QFour-bound-contradiction:"+j,qfour[j][0]>qfour[j][1]+9);
  const allArgs="t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree";
  ck("both-actual-calls-same-original-arguments",(source.match(new RegExp(allArgs,"g"))||[]).length>=3);
  ck("one-source-of-predecessor-witness",source.includes("a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP,"));
  ck("derived-width-from-same-grandpredecessor",source.includes("grand_width_fifteen (columnSum a V) V 4 hAad hVeight"));
  ck("same-P-reflected-recurrence",source.includes("(folded_carry_transition P W 10 hi10 hP.2.2.2.1).2"));
  ck("same-P-two-delayed-terms",source.includes("folded_delay_update P W 9 hi9 hP.2.2.2.1")&&source.includes("folded_delay_update P W 10 hi10 hP.2.2.2.1"));
  ck("same-P-two-emissions",source.includes("folded_emission_overflow P W 10 hi10 hg")&&source.includes("folded_emission_overflow P W 11 hi11 hg"));
  ck("same-P-low-and-reflected-zero",source.includes("hP9 hPLow9 hPcut10"));
  ck("retained-old-result-first",source.includes("exact ⟨hOld,hSeventeen,hOneTwo,hNotFour,hBound⟩"));
  ck("source-status-honest",obj("FINAL_STATUS.json").status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_SOURCE_AND_CLOSURE");
  ck("pending-native-source-review",obj("FINAL_STATUS.json").source_review===null&&obj("FINAL_STATUS.json").native_acceptance===null);
  const claim=obj("CLAIM_SNAPSHOT.json");
  ck("genuine-current-claim-identity",claim.task.taskId==="p196-r64-eight17-qfour-twelfth-correlated-support"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===1);
  ck("claim-snapshot-not-live",claim.status==="FROZEN_ROOT_SUPPLIED_SNAPSHOT_NOT_LIVE_AUTHORITY_ASSERTION"&&claim.native_execution_authorized===false);
  const priorReview=obj("authority/qfour_review/INDEPENDENT_SOURCE_REVIEW.json");
  ck("genuine-prior-review-status",priorReview.status==="PASS_UNCOMPILED");
  ck("genuine-prior-review-exact-body",fingerprint(files["authority/qfour_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="29b8937c788423a3da0f68569baf31217699f77d495024e70304ca2fb2e64926");
  ck("early-proof-audit-unchanged",fingerprint(source).sha256==="eb880effa10dfb6a6447a679f595329a400a026c66ce2e14302dd07e8e35ce95"&&fingerprint(audit).sha256==="cf0ac2f032bc4585388d393ab605ad6af615267611aeacb9c63493859b8bc202");
  return {schema:1,status:checks.every(x=>x.passed)?"PASS_AUTHOR_DATA_ONLY":"FAIL_AUTHOR_DATA_ONLY",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),source:fingerprint(source),audit:fingerprint(audit),new_model_executions:0,old_model_executions:0,Lean_executions:0,provider_original_requests:0,ref_mutations:0,qualification:"This is an author DATA verifier. It checks exact retained bodies, source/type/import/authority composition and literal existing-list arithmetic. It does not elaborate Lean, evaluate a new history model, provide an independent review or confer native acceptance."};
}
