/* Pure Guard24 author text checker. No network, compiler, controller, subprocess, ref, ledger, helper, source or archive execution. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}

const EXPECTED_INPUT_PINS={
  "parent_controller": {
    "git_blob": "74143c6da95b4f474f17340113bdad063d0a1400",
    "bytes": 68919,
    "sha256": "8d1e29c6c57e977163ad8cac060679fce210c6223eaf0ecdd7f59b3205bbb3f8"
  },
  "parent_workflow": {
    "git_blob": "77a20a447826a18e69eae5aa220d135b5600cdce",
    "bytes": 3910,
    "sha256": "69084ef4c39333e9180cafd895057dd766552bdbb9e0fa1191177ac4bae1018d"
  },
  "parent_manifest": {
    "git_blob": "cf16e9e7bdb8afd5aa4c717c4d46fcea8b4fcdde",
    "bytes": 65788,
    "sha256": "f01c40a60fd19f51b3765a7402b57836eaa3368aadf3892641d45e6614fbdcb7"
  },
  "controller": {
    "git_blob": "ea766171329a2ede9c551892b83c63eaf1250db2",
    "bytes": 68031,
    "sha256": "8c3ad6fa841c7d071e5904e0e2d61cfc278697a744d1b54a274f93e2d3a0aecb"
  },
  "controller_inverse": {
    "git_blob": "dbaf665872a5b719249da2489f72c7e281c6b6c1",
    "bytes": 260499,
    "sha256": "efb854e201459f9756047d0c9939dae8314c9f078f4a41b9331182a2ca089355"
  },
  "workflow": {
    "git_blob": "210f4967b77ab70716a2f38c86794849a2b24a3b",
    "bytes": 3892,
    "sha256": "d660f84775e0f7b6243b81d0062d0079f87ff49292639fbd279f4ab6cbcffce7"
  },
  "workflow_inverse": {
    "git_blob": "20920210fd2a6e6c977c4630ba231cbf84e8258d",
    "bytes": 10996,
    "sha256": "3c4473b4b950b6f7ad81c7393496343f0f70af3b55cb6134a1e6d12f5b790fdf"
  },
  "manifest": {
    "git_blob": "1b6d9671811f7c613c09383fad58fa0fd3321861",
    "bytes": 66332,
    "sha256": "5e765822b4bc9e1f71e681418335277a6994735a6abba1f4b073230a019e6a3e"
  },
  "selection": {
    "git_blob": "d6cba5750c48d4145e80b38c2d0ffb23ad46a537",
    "bytes": 66214,
    "sha256": "ec6ca772492d5a848a87596589afeb7346613e2f50c70363d5908c1fd62f6fe9"
  },
  "authority": {
    "git_blob": "0ee374cc650eb5dd43e13f7beae0c4a29bb0e346",
    "bytes": 23965,
    "sha256": "76707fed87b7ad87a7f43fbaf022e3b66ff9a4f36a2635077b3f0ad9acfadd09"
  },
  "template": {
    "git_blob": "95d5754ea5b5dc3d837447e9e4433861c441725b",
    "bytes": 1096,
    "sha256": "7db1b221bd11f26601df0fbfddfcf1a21f6cfd7c9f8eba0e83b6fef230a19fb9"
  },
  "interface": {
    "git_blob": "f54df9c53562483be5d810672573d93df6ca2d30",
    "bytes": 21275,
    "sha256": "78eb4ecef8bd6849a98356de43f638ece988b0b10c9f76cbca4cd43eff17ed0b"
  },
  "descriptor": {
    "git_blob": "9d37bcd886e57ed398133e719a98b98b2c46c42d",
    "bytes": 108302,
    "sha256": "174c0f4a4e728a4f96b138c3441c937365368dc3a8d7f492b9e751882e6c289f"
  },
  "catalogue": {
    "git_blob": "039baf250c84492f6d886ab1f4a764f1030c6d48",
    "bytes": 37431,
    "sha256": "1961b85f8037bc2d9a987700a84baaf599a89605bf221c68d03d915a92fef68d"
  },
  "restorer": {
    "git_blob": "487426dbd0aaf9a834ef81bcd86d25ce4ba4162b",
    "bytes": 15265,
    "sha256": "3e18aa5cb3907a1abf97ecf0448cd7194bb83b26562100af94310181014c3489"
  },
  "restorer_inverse": {
    "git_blob": "cc36bd9e670d8ebcfe6e325bb47199c86c13ee57",
    "bytes": 58358,
    "sha256": "fbf0e2d5e6d77543dac68eb1a8cd7cab7e68e470c37ba5a251bc4c5233e78c3d"
  },
  "validation": {
    "git_blob": "ca5b60dc45f2d91991242dc53e2b221a0f6537d4",
    "bytes": 21327,
    "sha256": "5bac84aa0b9dda7c3c5c033933a49a0b041441b96f1f544640443b49e2fe03be"
  },
  "validation_inverse": {
    "git_blob": "9130f3026482fba7226d6b131891e8eb6c196feb",
    "bytes": 62830,
    "sha256": "6b34b1084877706e60109b2b715a29aaa3cc3950c57b7fd492810de1d95f200b"
  },
  "main": {
    "git_blob": "993b716c05ad3857d2dd9b88381bbee2f416709a",
    "bytes": 9141,
    "sha256": "3b5b0051f726bb77a93d31a594c35cb43d0ec5cf2fc351b2eb133490fde3c770"
  },
  "main_inverse": {
    "git_blob": "3f5385e5d6f84c9ec9013d93dc25335c241245e9",
    "bytes": 24203,
    "sha256": "62fc334cab3a9c06184f3b17c1bb179bba05aaf38a28ea8f30e37d1559361f61"
  },
  "finalizer": {
    "git_blob": "70686b2b063e5e8d08f84e1ad71b1cff8bb87849",
    "bytes": 2207,
    "sha256": "16d3d244301605566b9fd030de718c0464447d09a6ef78acf00d6e9e3967867f"
  },
  "finalizer_inverse": {
    "git_blob": "521ed08c06918ea228c2ce983276d106a1424602",
    "bytes": 12937,
    "sha256": "99b37cca4b67024b72eeadc08c5f7a756753e5b4c6b6c5899a3bb5c4d2531339"
  },
  "graph": {
    "git_blob": "9378351a328d5e4050745e3e760cece7514ba0fa",
    "bytes": 30545,
    "sha256": "6aed2075678a53c53d38cd183bbac2b34f7192085405145607fcf870108650a0"
  },
  "bundle": {
    "git_blob": "a716110adc5cd16f1442f655644ae447562e9fbb",
    "bytes": 146309,
    "sha256": "cde3ba34b63c0ca9df44e3d62d29be835f10a254c1e9f6a2e03cbdace1fe2fae"
  },
  "parent_bundle": {
    "git_blob": "c15d46e22e6919aadf3c9bb44634721e813d3e9b",
    "bytes": 145731,
    "sha256": "75fd7ec65981b131d895fcb85e80cd1896acba2718fcba16cce8061a7b6f2601"
  },
  "types": {
    "git_blob": "af5d55b3f526f176be184c0383ae81ad4222d213",
    "bytes": 335728,
    "sha256": "d5ffa6690a49ca6a6a9189f7cab215c543f8f57b4ec121e528554c4b04fdda2e"
  },
  "parent_types": {
    "git_blob": "ee83cf66205004b066002bcc6d11d92f14b8d28c",
    "bytes": 335706,
    "sha256": "86506933595ac178c4e3e1da8f19ec9fd3b5b827981b874c973d9cadf4a01934"
  },
  "context": {
    "git_blob": "26f8597b571fe0eb0375b31af2affee08268b430",
    "bytes": 49845,
    "sha256": "0770f25af2f5e1fde19e4b0be4812542eb1d34fbcc50be60e329c70e2194db36"
  },
  "parent_context": {
    "git_blob": "fb765b2792401975ef960270b90f1943658c501e",
    "bytes": 50172,
    "sha256": "f805c3f68fda9ab5f8b2f0e8bf7eb7a7866d3220c4fc7593a9b32d38e2f2b3ac"
  },
  "adoption": {
    "git_blob": "1232ad8d8b4625ccd8ecf35870b70ae769eada14",
    "bytes": 5584,
    "sha256": "8efa60eb1534322d4756b27c3ad074aeadd9ea72923113ce86d22794aebd475c"
  },
  "cache": {
    "git_blob": "47bdc2d04470a1e8831ee69b87d80165e3752478",
    "bytes": 307993,
    "sha256": "937a9d0fc43cee552bc2c6396711e8f11f32c7728f1213dc470096ebb5a6be70"
  },
  "batch": {
    "git_blob": "3a4d774916a45051f428440d76e0101598f33cd5",
    "bytes": 278552,
    "sha256": "cb6dc78445fca59d9cba33269c93b1c9c017a3b3bc4b7f49737d695f28ffc339"
  },
  "inventory": {
    "git_blob": "ac82ebcc7cba8e17d5c45e65844e44fb23a91435",
    "bytes": 66109,
    "sha256": "93c89b7f7d532c8f6eeb20e9d4c0b55e3b0f6963c0e2b882ecbb54499de7f63f"
  },
  "custody": {
    "git_blob": "43eeb5982e16f3dd76844741d79e68847f128779",
    "bytes": 6594,
    "sha256": "0592a17f22fc1460f1c887ecf6656e3fd89f3a942107450fd9c39f9f7da8f02a"
  },
  "cloud": {
    "git_blob": "97b4a2bf3745b162bc8d6adee3f91edc96ef3ee6",
    "bytes": 24129,
    "sha256": "20d5f1b4322cd4e146b586e1a5e693521925e31cd66849eba0d3a6df5759b006"
  },
  "copy1": {
    "git_blob": "d100dd49120a0f851b2410178bc5057d1efc75fb",
    "bytes": 4534,
    "sha256": "0e5f1004fd4a23e741744f9dc4094843751c8628a7aa861423711161424500e1"
  },
  "repair_api": {
    "git_blob": "5d178375115b2017705f9601be0c7fd64ff3632a",
    "bytes": 91810,
    "sha256": "1f795fa99e0ae6038764e5be15d03b89289831555501591f7324419ba8c65ce2"
  },
  "repair_peer": {
    "git_blob": "c93d49cf628328cd4a44c523a0abdc906a0aac5e",
    "bytes": 3882,
    "sha256": "c94eaa12f72534d6b458fed54c0017c84d62ced63192ff3537351a4d3950a1a4"
  },
  "data_inverse_index": {
    "git_blob": "455e935bdc0bebdccb4ab016704b6fdcb89b3097",
    "bytes": 9159,
    "sha256": "d2ccc85992a17cf151a6e2dba4e45d751172b08e86af953618fb58e4c73f24b1"
  },
  "data_inverse_PRIOR_DESCRIPTOR": {
    "git_blob": "69d833ca59701ef74179891eecb73a6582254103",
    "bytes": 205158,
    "sha256": "3ae3522c8a1186029168ea2bac7ad3b3360dd503d0e46de2039cbf4e3637d307"
  },
  "data_inverse_CARRIER_CATALOG": {
    "git_blob": "72d0d859482833261fbc22d1e086e583e0d5315d",
    "bytes": 83068,
    "sha256": "be731a1e13b6c98c241c760564a2904ad3ae3b9b33990c43630901fcc244010a"
  },
  "data_inverse_SOURCE_BUNDLE": {
    "git_blob": "ea9e817071e26bd36436587f40ad0eefee8e5c0a",
    "bytes": 52385,
    "sha256": "358487c42e5519c4f9d418dff82ee343f4639eb2748b72a0e9d495f6011a5620"
  },
  "data_inverse_DEPENDENCIES": {
    "git_blob": "44652154af8c0daa320bb5c4a11c73662c561e39",
    "bytes": 8307,
    "sha256": "fa4bb4f182eb18f40be17a6c618e3b5dd11e8eafc238eefce9a3c432ba789149"
  },
  "data_inverse_SELECTION": {
    "git_blob": "49eda7c392833e65140984e6457aeee509506517",
    "bytes": 33585,
    "sha256": "9b007b096949718fe175ea906af1b21b668382187d12cd760d01f7be4dd957fd"
  },
  "data_inverse_MANIFEST": {
    "git_blob": "bcd6a1487d9f4af40c1eaba4c64998eacbbc98b3",
    "bytes": 34216,
    "sha256": "df7ffe7efcf657cdf01e10969c34757cba7e7c842a95c4b4cf1b0ee20b3601fc"
  },
  "data_inverse_AUTHORITY": {
    "git_blob": "769d92790da1351c7e0bf475a2ae0881dff86686",
    "bytes": 29245,
    "sha256": "81d74542244deab102fd0756d2181b02b2c57efd45df106f1ceba1df42882256"
  },
  "data_inverse_ACTIVATION_TEMPLATE": {
    "git_blob": "e7afbc2454b217210b12d09080df6d894c9055d7",
    "bytes": 3944,
    "sha256": "7ba32202146b10c41425fced0b75deaac49af6dc6f6ccb45e6ae83aa0c0df1d5"
  }
};
function applyJsonDelta(input,delta,reverse=false){
 let root=JSON.parse(JSON.stringify(input));
 function at(path){return path.reduce((a,k)=>a[k],root);}
 function put(path,value,remove=false){if(!path.length){root=value;return;}const parent=at(path.slice(0,-1)),k=path.at(-1);if(remove)delete parent[k];else parent[k]=JSON.parse(JSON.stringify(value));}
 for(const o of reverse?[...delta.edits].reverse():delta.edits){
  const op=reverse?{replace:"replace",add:"remove",remove:"add"}[o.op]:o.op;
  const wanted=reverse?o.before:o.after;
  if(op==="remove")put(o.path,null,true);else put(o.path,wanted);
 }
 for(const o of [...delta.orders].sort((a,b)=>b.path.length-a.path.length)){
  const obj=at(o.path),keys=reverse?o.before_keys:o.after_keys;
  if(keys.length!==Object.keys(obj).length||keys.some(k=>!(k in obj)))throw Error("order keys");
  put(o.path,Object.fromEntries(keys.map(k=>[k,obj[k]])));
 }
 return root;
}

function checkGuard24(input){
 const checks=[],findings=[];
 function ck(name,ok){checks.push({name,pass:Boolean(ok)});if(!ok)findings.push(name);}
 for(const[name,pin]of Object.entries(EXPECTED_INPUT_PINS))ck("whole input "+name,typeof input[name]==="string"&&equal(textPin(input[name]),pin));
 if(findings.length)return{status:"INPUT_IDENTITY_REJECTED",comparisons:checks.length,findings,checks};
 const j=n=>JSON.parse(input[n]),p3=p=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));
 const m=j("manifest"),a=j("authority"),s=j("selection"),d=j("descriptor"),cat=j("catalogue"),b=j("bundle"),types=j("types"),graph=j("graph"),cache=j("cache"),adopt=j("adoption"),batch=j("batch"),inv=j("inventory"),cloud=j("cloud"),copy=j("copy1"),ctx=j("context"),prior=j("parent_context"),api=j("repair_api"),peer=j("repair_peer"),intf=j("interface");
 ck("disabled author authority",a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.execution_authorized===false);
 ck("disabled controller",input.controller.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"'));
 ck("inert template",j("template").stage_commit===null);
 ck("manifest pin literal",input.controller.includes("MANIFEST_PIN="+JSON.stringify(EXPECTED_INPUT_PINS.manifest)));
 ck("authority pin literal",input.controller.includes("AUTHORITY_PIN="+JSON.stringify(EXPECTED_INPUT_PINS.authority)));
 ck("workflow controller pin literal",input.workflow.includes("CONTROLLER_PIN="+JSON.stringify(EXPECTED_INPUT_PINS.controller)));
 ck("selection manifest equal",equal(Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k)))));
 for(const k of ["selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze"])ck("authority "+k,equal(a[k],m[k]));
 ck("unchanged official runtime/limits",equal(m.runtime,j("parent_manifest").runtime)&&equal(m.limits,j("parent_manifest").limits));
 ck("fixed counts",m.counts.saved_git_objects===38&&m.counts.restored_object_bytes===29677440&&m.counts.saved_git_payload_bytes===20377817&&m.counts.new_guard_sources===7&&m.counts.source_bytes===97730&&m.counts.driver_bytes===32634&&m.counts.new_public_types===88&&m.counts.total_source_ordered_axioms===37);
 ck("zero external acquisition",m.counts.new_external_archive_acquisitions===0&&m.counts.first_carrier_objects===0&&a.new_external_archive_acquisitions===0);
 function invText(name){
  const x=j(name),previous=x.previous?x.previous.text:x.before_utf8,current=x.current.text||x.after_utf8,previousPin=x.previous||x.parent;
  let f=previous;ck(name+" previous",equal(textPin(f),p3(previousPin)));
  for(const[oIndex,o]of x.operations.entries()){const pos=o.offset_utf16??o.start_utf16;ck(name+" region "+oIndex,f.slice(pos,pos+o.before.length)===o.before);f=f.slice(0,pos)+o.after+f.slice(pos+o.before.length);}
  ck(name+" forward",f===current&&equal(textPin(f),p3(x.current)));
  for(const o of [...x.operations].reverse()){const pos=o.offset_utf16??o.start_utf16;ck(name+" reverse region "+pos,f.slice(pos,pos+o.after.length)===o.after);f=f.slice(0,pos)+o.before+f.slice(pos+o.after.length);}
  ck(name+" reverse",f===previous);
 }
 for(const k of ["controller_inverse","workflow_inverse","validation_inverse","restorer_inverse","main_inverse","finalizer_inverse"])invText(k);
 function spans(t){const z=[...t.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return Object.fromEntries(z.map((x,i)=>[x[1],t.slice(x.index,i+1<z.length?z[i+1].index:t.length)]));}
 const before=spans(input.parent_controller),after=spans(input.controller);
 for(const n of intf.immutable_functions.literal_names)ck("literal body "+n,before[n]===after[n]);
 const loop=t=>t.slice(t.indexOf('    for index,target in enumerate(m["build_order"]):'),t.indexOf("    dependency_calls="));
 ck("source type gate literal",loop(input.parent_controller).replace("ORIGINAL_GUARD23_SOURCE_BUILD","ORIGINAL_GUARD24_SOURCE_BUILD")===loop(input.controller));
 const tail=t=>t.slice(t.indexOf('if __name__=="__main__":'));
 ck("failure tail literal",tail(input.parent_controller)===tail(input.controller));
 const vl=t=>t.slice(t.indexOf("    for i,t in enumerate(targets):"),t.indexOf("    all_rows="));
 ck("full type validation literal",vl(input.parent_controller)===vl(input.controller));
 ck("current type schema/status literal",input.validation.includes('"'+types.schema+'"')&&input.validation.includes('"'+types.status+'"'));
 ck("complete prior930 pin literal",input.validation.includes("previous_pin="+JSON.stringify(EXPECTED_INPUT_PINS.parent_context))&&equal(ctx.prior_context,{git_blob:EXPECTED_INPUT_PINS.parent_context.git_blob}));
 ck("exact actual23 no-reentry addition",ctx.count===931&&prior.count===930&&equal(ctx.excluded_source_ids,prior.excluded_source_ids.concat(["0a19622300e57b8ee24aced6de54dbefc47bf090"])));
 ck("one rejected and six blocked",batch.results.length===1&&batch.results[0].status==="REJECTED"&&batch.imported_type_audit_results.length===0&&equal(ctx.entered_guard23,adopt.consumed)&&equal(ctx.guard23_uninvoked,adopt.uninvoked)&&adopt.uninvoked.length===6&&adopt.source_and_type_admissions.length===0);
 const members=new Map(inv.files.map(x=>[x.path,x.pin]));
 for(const r of ctx.guard23_uninvoked){ck("uninvoked "+r.index+" preserved",equal(m.build_order[r.index].source,r.source)&&!ctx.excluded_source_ids.includes(r.source.git_blob));ck("uninvoked "+r.index+" original evidence",equal(members.get("source_"+r.index+"/UNINVOKED.json"),r.evidence.uninvoked)&&!members.has("source_"+r.index+"/SOURCE_CONSUMED.json"));}
 ck("all current identities fresh",m.build_order.every(t=>!ctx.excluded_source_ids.includes(t.source.git_blob)));
 ck("actual23 cache copied38",cache.restored_rows.length===38&&cache.verified_new_guard_objects.length===0&&equal(batch.restored_original_cache,cache.restored_rows));
 const seen=new Set(["Std","Lean"]);
 for(let i=0;i<38;i++){
  const r=d.saved_git_providers[i],q=cache.restored_rows[i],route=cat.rows[i],bind=r.qualification;
  ck("provider"+i+" whole original row",equal(bind.document,EXPECTED_INPUT_PINS.cache)&&equal(bind.path,["restored_rows",i])&&equal(textPin(canonical(q)+"\n"),bind.whole_row_digest));
  ck("provider"+i+" exact source/object/imports",["module","source","object","imports","kind"].every(k=>equal(r[k],q[k])&&equal(route[k],r[k])));
  ck("provider"+i+" no scope promotion",bind.original_scope_preserved===true&&bind.new_full_type_credit===0&&q.new_full_public_type_credit===0);
  ck("provider"+i+" topological original imports",!seen.has(r.module)&&r.imports.every(n=>seen.has(n)));seen.add(r.module);
  ck("provider"+i+" exact saved route",equal(r.carrier,route)&&(route.route==="RAW_GIT"?equal(route.payload,r.object):route.route==="BOUNDED_ZLIB_GIT"&&r.module==="P196.Foundations.LychrelDigitSums"));
  if(i<37)ck("provider"+i+" original retained bytes witness",equal(q.retained_carrier,route)&&equal(members.get("restored_"+i+"/RESTORE_RECEIPT.json"),r.original_restore_receipt)&&cloud.retained_and_omitted.some(x=>equal(x,{path:route.retained_path,pin:route.payload})));
  else ck("Normalize saved raw and unchanged six audits",equal(q,copy.copies[0])&&q.original_ordered_audits.length===6&&equal(q.original_ordered_audits,d.normalize.original_ordered_audits)&&equal(route.payload,members.get(d.normalize.original_output_member.path))&&copy.counts.new_external_archive_acquisitions===1&&d.normalize.current_acquisitions===0);
 }
 ck("saved38 exact bytes/routes",cat.rows.reduce((n,r)=>n+r.object.bytes,0)===29677440&&cat.rows.reduce((n,r)=>n+r.payload.bytes,0)===20377817&&cat.rows.filter(r=>r.route==="RAW_GIT").length===37);
 ck("six bundle rows literal",equal(b.rows.slice(1),j("parent_bundle").rows.slice(1)));
 ck("six targets literal",equal(m.build_order.slice(1),j("parent_manifest").build_order.slice(1)));
 ck("78 type rows literal",equal(types.rows.slice(10),j("parent_types").rows.slice(10)));
 ck("six type modules literal",equal(types.modules.slice(1),j("parent_types").modules.slice(1)));
 const get=(o,p)=>p.reduce((x,k)=>x[k],o);
 for(let i=0;i<7;i++){
  const t=m.build_order[i],r=b.rows[i],driver=t.public_type_audit;
  ck("source"+i+" full bytes",equal(textPin(r.full_source),t.source)&&equal(textPin(r.full_driver),driver.source));
  ck("source"+i+" literal source and driver audit names",equal(r.full_source.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),t.literal_ordered_audits)&&equal(r.full_driver.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),driver.literal_ordered_audits));
  ck("source"+i+" current dependency order",!seen.has(t.module)&&t.imports.every(n=>seen.has(n)));seen.add(t.module);
  const rows=types.rows.filter(x=>x.source_index===i);
  ck("source"+i+" public count",rows.length===t.public_type_count&&(r.full_driver.match(/^example\b/gm)||[]).length===t.public_type_count);
  for(const c of rows){
   const n="type"+i+"."+c.type_index;
   ck(n+" complete source span",r.full_source.includes(c.complete_source_declaration)&&r.full_source.slice(c.source_header_start_utf16,c.source_header_end_utf16)===c.complete_source_header&&equal(textPin(c.complete_source_header),c.source_header_identity));
   ck(n+" complete imported example",r.full_driver.slice(c.driver_example_start_utf16,c.driver_example_end_utf16)===c.complete_imported_example&&equal(textPin(c.complete_imported_example),c.imported_example_identity));
   ck(n+" complete owner binding",equal(c.source,t.source)&&equal(c.driver,driver.source)&&equal(c.api,t.author_api)&&equal(c.type_api,t.driver_authority.api));
   if(i===0){const dc=get(api,c.source_declaration_path),pt=get(api,c.type_contract_path);ck(n+" current API declaration/type",dc[c.source_declaration_text_key]===c.complete_source_declaration&&pt[c.type_header_key]===c.complete_source_header&&pt.full_type===c.complete_source_type);}
  }
 }
 ck("current source0 Root peer",equal(p3(peer.subject.source),m.build_order[0].source)&&equal(p3(peer.subject.driver),m.build_order[0].public_type_audit.source)&&peer.status===m.build_order[0].source_authority_binding.peer_status);
 ck("graph exact38 saved providers",equal(graph.providers,cat.rows.map(r=>({...Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,r[k]])),transport_kind:"SAVED_GIT_PROVIDER"}))));
 const all=new Map([...graph.providers,...graph.selected].map(r=>[r.module,r])),reach=new Set();
 function visit(n){if(["Std","Lean"].includes(n)||reach.has(n))return;ck("needed module "+n,all.has(n));if(!all.has(n))return;reach.add(n);all.get(n).imports.forEach(visit);}
 graph.selected.forEach(x=>visit(x.module));ck("exact45 necessary modules",reach.size===45&&all.size===45);

 const dataNames={PRIOR_DESCRIPTOR:"descriptor",CARRIER_CATALOG:"catalogue",SOURCE_BUNDLE:"bundle",DEPENDENCIES:"graph",SELECTION:"selection",MANIFEST:"manifest",AUTHORITY:"authority",ACTIVATION_TEMPLATE:"template"};
 for(const pair of j("data_inverse_index").pairs){
  const delta=j("data_inverse_"+pair.name),current=j(dataNames[pair.name]),previous=applyJsonDelta(current,delta,true);
  ck(pair.name+" exact JSON reverse",equal(textPin(JSON.stringify(previous,null,2)+"\n"),delta.previous));
  ck(pair.name+" exact JSON forward",equal(textPin(JSON.stringify(applyJsonDelta(previous,delta,false),null,2)+"\n"),delta.current));
 }
 ck("current main saved only",input.main.includes("ready,restored=restore_saved38(m,imports)")&&!input.main.includes("restore_run_normalize("));
 ck("current finalizer saved38 only",input.finalizer.includes('"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"')&&!input.finalizer.includes("COPY_ONLY_RUN_NORMALIZE")&&input.finalizer.includes('"new_source_type_object_payloads_omitted":0'));
 return{schema:"P196_GUARD24_AUTHOR_TEXT_CHECKS_V1",status:findings.length?"FINDINGS":"PASS_STATIC_ONLY_NATIVE_PENDING",comparisons:checks.length,findings,checks,execution:{controller:0,source:0,driver:0,helper:0,provider:0,archive:0,endpoints:0}};
}
