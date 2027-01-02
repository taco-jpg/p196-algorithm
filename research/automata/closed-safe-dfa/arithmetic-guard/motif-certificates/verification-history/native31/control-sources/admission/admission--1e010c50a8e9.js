/* Pure current-byte observer. No network, compiler, provider, native process, activation or ref action. */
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

const NATIVE31_ADOPTION_BINDINGS={"schema":"P196_FINITE196_NATIVE31_ADOPTION_BINDINGS_V1","plan":{"git_blob":"10446ecd0c6b43d868de127a96e9fdbb0cec8eeb","bytes":342768,"sha256":"fe3f4c263dac53eb7ec053f81a5012e600829f5f296ed30bb8bcb8ac2ae5702e"},"observer":{"git_blob":"d96ec2acfd8a1fe1b5dd47b08f45cfb9cad8bfeb","bytes":29366,"sha256":"7886cf7ee6ed38d57434abc23127f06d4e806d82d8a8927300472bd9c5658642"},"observer_schema":{"git_blob":"b5c02b3cdcd1663a5d2f72f2175800b59669e73f","bytes":7390,"sha256":"d953a4c2d3ab5b453ae2d7f0c40902df10249693d859ec9a6ebca8f336ea6db8"},"observer_peer":{"git_blob":"b4585b40786ecbe4f990a67565a17bcc5664a10d","bytes":2441,"sha256":"0ffb4dac7e7d007287636092787350f0988b5a72c71db9d499f86be8be2befd0"},"prior_providers":{"git_blob":"1a5c9038ddd5f963872d918195be0a4525c19a23","bytes":866718,"sha256":"d02cd8f3f9ddb8bbd2150622bb7517377a143b79c25127dda347a1388deee342"},"prior_consumption":{"git_blob":"2ba1208e8ce07ce707e49e59e9ebd2fb64cfc8a4","bytes":56941,"sha256":"7e2187d85fa820ade499de9c760b96f43f36432710189345be9bfbe1d998e8ff"},"prior_adoption":{"git_blob":"82b5da4b5fa5f90b296a81417ec2744785229e2b","bytes":95914,"sha256":"73559de41b9a37749b88b247bb0eba4805d993f2248083d0c3a905579ab6cd88"},"origin":{"run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c","attempt":1,"run_number":1},"expected_counts":{"copied_providers":185,"copied_object_bytes":98338896,"new_sources":5,"source_bytes":95250,"drivers":5,"driver_bytes":6433,"public_types":8,"ordered_audits":7},"parent_schemas":{"providers":"P196_ACTUAL185_QUALIFIED_PROVIDER_TABLE_V1","current":"P196_CURRENT_ORIGINAL1114_CONSUMPTION_V1","adoption":"P196_FINITE196_NATIVE30_ROOT_ADOPTION_V1"},"historical_native11_pre_entry":{"closure":{"git_blob":"b2c7ec06304b93204cb5f67e1b79aa5426443d37","bytes":6495,"sha256":"d8eb74a4a965ac99fd75702745bde8023c0c2954952e3259fe91739a29514805"},"status":"CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY","source_entries":0,"type_entries":0,"admissions":0,"consumption_delta":0,"actual_observer_invocations":0,"retained_authority":{"adoption":{"git_blob":"737545e4e9212e2675baa2e8200ed6d2d9ca96b9","bytes":51744,"sha256":"da02b2ba7f2a373e984dd22d21168e2f24ab9bb8e95fc3854f82b37b7aac869a"},"actual127":{"git_blob":"4f02b3f52166e8990e2f20c9f2b2892ade9b0f28","bytes":524384,"sha256":"c43a7e877c601875faf7708c5a6f4b4615ec16ea6aa0c7398654c8672b5746da"},"current1033":{"git_blob":"708a03f97f0c1bbef749111990714e67cd05c71a","bytes":52313,"sha256":"20874ead933eef365025266a2bae914444ad63896c9b21e06838a8218d721665"}},"all_selected_sources_remain_unentered":true},"prior_native12_adoption":{"git_blob":"2e001c14b733a1586bbc3c59a88cf0d230514521","bytes":36316,"sha256":"9cd2bef2690fa0ac4edb1e3d8e043e2e61645ca2b15592bb1b0899d1b3104031"},"prior_held_base_safety_adoption":{"git_blob":"18824a3472d6f46ea179a80c35663500ea47acee","bytes":22204,"sha256":"1adbadc1c7a391d15690dae59f4f89e034fe54380f16716f7602b1f70e70040c"},"actual_evidence":{"observation":{"git_blob":"7dbdbc729bb8cbdc6164c93cfc015ece87c43c61","bytes":98859,"sha256":"749ba7ec567ba9cca1818992529735c7dfbe98b0a374950b358ff6fd9097dd24"},"observer_input":{"git_blob":"84e625e79998759e435d209653198c561a5aef51","bytes":43904,"sha256":"0a8968d11bd4c8bf31d9c6e1eac7aab5ea8e25ce38da2eadc79603d1a82f5354"},"member_readback":{"git_blob":"df9be603799a906be50cc0e52f4b6ee0b19f7ea0","bytes":37096,"sha256":"35be43b9b4a9da2f8598511e6774d93fd2a7ec9ab09bbec2cdf662e46695801e"},"custody":{"git_blob":"baee48625a318bd507b8479d25bbb4f056910edc","bytes":3811,"sha256":"aff5bab63d3de588854aad7b50909e1aed213b91e20ac43f0c95ac30349d951c"},"physical_stage_readback":{"git_blob":"7253c1956ed70f0c757525de6602b8f1bf6f23b4","bytes":28365,"sha256":"830fdb342af78f15d230cb7d102f634686b5fec16207d2f28a71c6aaaa3c63a0"},"physical_commit":"e54c1777b87306318c227d2d1f452e3d302ec645","raw_tree":"4963fc54a6fe0548c95ce81937e30b2f6a0bfd01","observer_receipt":{"git_blob":"d435a0411ef0955aaaccf28be9e6fbc506e68dc8","bytes":3391,"sha256":"0e4ee3141d8f70e110b9a99f9237be868caaf2e82073ad0f4158edd6d093c80f"},"observer_entry":{"git_blob":"5e9a2bf4f29e7ca3c25305b0d2fbe39291119f5c","bytes":1014,"sha256":"b2d5688d42df03e6a5a372bda3fd1ffb327315069dcc3a1ecd2febfaa9113ff9"},"original_log_receipt":{"git_blob":"79d81a5aa15c7682f68a852e76a75dff7fc330eb","bytes":644,"sha256":"5365e3d2c2abb4008867028b4a97549728baa92946ec6fb3d47c98e7ecc4e5f3"}},"observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native16_observer_execution":{"actual_observer_invocations":2,"complete_results":1,"original_job_log_requests":1,"first_invocation_status":"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE","first_invocation_completion":"NOT_ASSERTED","invalid_serialization":{"git_blob":"0967ef424bce6791893e9a57bb952f80fd536e93","bytes":3,"sha256":"ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"}},"prior_native16_observer_history":{"observer":{"git_blob":"ff0d8877452e0e2e1b3f5e60d5b1105b4d207a24","bytes":29366,"sha256":"01b382470205df761af52ba423549117c15d60f01e8a7d8cc2d7d8bc6587b8f9"},"plan":{"git_blob":"0c2253aa9c204ec2b66b2882ec1419aa23f36c3b","bytes":199180,"sha256":"66935364388ba11ee46d2942162ce33687d41fb042a49d98dd16ed6160edf7a6"},"input":{"git_blob":"e5cc0fc760b0433c7d93097352f3cbaea6dcb622","bytes":41191,"sha256":"8f74217b4d397cd68da02f0afec94beacca6eaec7cc7ad83782d277e67436785"},"valid_observation":{"git_blob":"c3385d0d457f3556ba036fcec99f566839d50c08","bytes":89029,"sha256":"40cd48ea1b06a4635a27cd81f2b4a19f8da5f08c87ee5a46ec84cae182f4d8ea"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"},"ratification":{"git_blob":"4d837c8e839728dc9bf1c096d27c7f9984caad6c","bytes":3897,"sha256":"4447609be3ab827a1421101e92e682ccd413fdbaa3f1aefd568ad2a015b7fc44"}},"prior_native17_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native17_ratification":{"git_blob":"b257cd6900e2b524fa525d7d11575f766068309f","bytes":3724,"sha256":"42bfb8ee5a499ef565c48d0037e4489fc86da037ae4983d6ec2f1504e0356f7e"},"prior_native18_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native18_ratification":{"git_blob":"4c893c6a850becf69f18b2ca03cc345866f2bcb0","bytes":4057,"sha256":"c93e30e06af69a501754e8c62d5ba3bbaef98df5c4f9faaf201b2fc541cff10f"},"prior_native19_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native19_ratification":{"git_blob":"5d7cae83d7adfbabef03ec04eed0755036ad6c1c","bytes":3985,"sha256":"d2d75033eeab0036323ac3b6a033f58d52378e2e4f28850c9bba2148ccfba91d"},"prior_native20_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native20_ratification":{"git_blob":"657d6c000f8f4923c84dda6c8cdc3bd4a2955bf7","bytes":4696,"sha256":"9270d0b9f4683c1a017b8c5ff379b4629221f1b8f599a5c8ebe2d5871e24d323"},"prior_native21_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native21_ratification":{"git_blob":"b2fe4f45c4086850145ffdfe8e282f10ec8ec039","bytes":6056,"sha256":"b34726bd01aee22d88dddff1943561a8595c75c09826ba50eff302cc196a43e0"},"prior_native22_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native22_ratification":{"git_blob":"ce506f15df7d2e8ca019f88652f61231b589356e","bytes":5402,"sha256":"2c417177fd5a4e5a75a415da357f187af41aa6cdbeebb312059f6c797dd74c7b"},"prior_native23_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native23_ratification":{"git_blob":"3ae00d0e092328b95a13249ba4ff5b257f083779","bytes":6008,"sha256":"8d79fee9fa9a38b0264c5e6d5d5d81245847093be62103e74bad2bd074a87e40"},"prior_native23_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"activation_receipt":{"git_blob":"4032717e17b1db7d9d83ff2beb39b6894cb14d0e","bytes":3863,"sha256":"cee75369c025fa003844a29e5c26367668fe5da35c5f30656d45f63f6e16e2f8"},"lost_CAS_no_entry":{"git_blob":"7f8c92af2f650c1c391c8acf081c232ad6500737","bytes":1001,"sha256":"7d179abe8249939286003b57970e9ed74f7121e8e70050ef470ce14fee585856"}},"prior_native24_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native24_ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"},"prior_native24_data_adopter_history":{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}},"prior_native25_zero_entry_history":{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false},"prior_native24_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}},"prior_native26_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native26_ratification":{"git_blob":"5a8cae0bb3626bc63570f8623c7d649739bd6e56","bytes":14858,"sha256":"36b4e4e212fc50593863489755dfa17a49e5f1d858046dc62e1ab2ebb62e0513"},"prior_native26_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"3c35917a3f611dc2dfa61d035e6073efec3c7e78","bytes":1860,"sha256":"5fa47fc8f16121ee7c0c74436b94e6acd4f8aa124847677703b80cc101dd2c61"}},"prior_native26_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"306eec71390a486e5002ca44df56e8d3b5ca5775","bytes":4056,"sha256":"b239f8b6f92c160156b3733f536737791542f0a03628c75a1cb95668ae4bcff8"}},"historical_native24_adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"prior_native27_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native27_ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"prior_native27_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fa89b161b05a75a42dc46076c299c0d6ef900a52","bytes":1950,"sha256":"8ddcd1fabfdb803072c2a0364b037bcd067df9793534ae4d2205781af60d512a"}},"prior_native27_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"origin":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}},"historical_native26_adoption":{"git_blob":"6e0d52122235e2740dc67e5e5da6d041aea0c832","bytes":74256,"sha256":"acd42a2e486693f349d3247e12a0c726d92bc6f3022265ed0c5919d22a37c2cd"},"prior_native28_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native28_ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"prior_native28_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fdfccf2a90314687ac42af5ffd28cbe3bc878a3f","bytes":2014,"sha256":"c7afb3cb417c56ebdb20aec6ef297912fca763aab3b14a450b7b296c36e663a2"}},"prior_native28_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"origin":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}},"historical_native27_adoption":{"git_blob":"78826c7bff553ec8756c1a9eb7ebd97258d77418","bytes":65174,"sha256":"673dd9a230b2bf7a830bd0bd4469043ea3d9ba6a6a3889f45a42d4f77c73bf4a"},"actual_physical_checkpoint":{"commit":"e54c1777b87306318c227d2d1f452e3d302ec645","tree":"e551428732538f82df2405dfc95abfab3d780ae5","parent":"a7f4c4ff487186540848d41f5c8a68bf47e39e2b","paths":142,"attempt":1},"actual_member_prefix":"research/checkpoints/494839-finite196-native31/original/","prior_native29_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native29_ratification":{"git_blob":"cf601f9d9a09176e7c9e8081828df4ba4cd70d99","bytes":50596,"sha256":"ec5021b142cabe9fbe55148706669af0c4f118e4388dac5b3884688a711071f7"},"prior_native29_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"0fcb517056abbef54111d338b5840cbe8d6f40f6","bytes":2398,"sha256":"3abd61f6c67f774a33753ac906d924bfb0247eeb4946b92895d820a94b2ffef1"}},"prior_native29_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"ae73cf14d249530ede3e43f4dbc67281bb0ad4a8","bytes":1843,"sha256":"f0a4edfc4eadc2e8758ae48159ecd0c87602ac05a0ff69d05704ec2be5d403c9"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"35254a0496051e04b74228aa75402744d83ec5b5","bytes":349,"sha256":"e699ce6c06d6d0a260834c47fe013a1de3fa9d98bb12729c8276505b579399b1"},"activation_receipt":{"git_blob":"2d0c311192a59b807505f23a380c042f60ed36eb","bytes":2697,"sha256":"7f5fb6fb0cc3289200262c0b4dfc9200779354219710159f4ba79066480e3e62"},"canonical_path_readback":{"git_blob":"fc0a09d1767f0fe84564c5e9147cc0feb8739ae4","bytes":1369,"sha256":"7932477c626d1e4de7888d9ed7a82c69ff8ff56b920e2769e3bfff13587afda7"},"qualification":"The first call failed on a read-only uppercase-path lookup before activation creation. Root added the identical controller blob at the already-required uppercase path. The second publisher call created the sole original native activation; no compiler replay occurred."},"historical_native28_adoption":{"git_blob":"f09d7ee1111db9b04831cbc8e6328efc01042000","bytes":65653,"sha256":"24658d4272f9a31689c11b4fa9fffb207d24319a1a711dea855c777036db153e"},"control_publisher":{"git_blob":"a3b48cc28ed214a23275fddcde282fe42af21195","bytes":5163,"sha256":"e57a9105aa9904dd3eced8feb519c15f59abbaafe277a7f3b31543ededfc76a0"},"observer_interface":{"git_blob":"01c1873f8d497cf5c51eb29311a178ac84024df6","bytes":20703,"sha256":"a54076648430d68260ebf2ec0bfbe8ef9cf6c0bc7cc2b85a27d3016f54e17b26"},"historical_native29_adoption":{"git_blob":"e5fb1b1d7f6da1840294872fd4c2e282f1a18422","bytes":127527,"sha256":"17b6cfa949e4369bccc4d2ae14653b9b4d30c1ac11365c92617073d6852d436a"},"prior_native30_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native30_ratification":{"git_blob":"f2ca998e11cfce605a716f6e94e87f813f6d18d2","bytes":40806,"sha256":"607e58bcf9a63f59eb5f4f2c72e064a57bb70e26f60811eee3aa6a0b3a4605b5"},"prior_native30_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"d428dec337ec71c69ee86b56a640599db619af81","bytes":2433,"sha256":"ed25deeaba8d1b4d0953f23562c72ab369e4c1314a52f850cc9e117e5b4373c4"}},"prior_native30_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"04faf0c46016a1d14883d29cb5003e07052c8c81","bytes":2916,"sha256":"eac93167a72e182b4a895493b8c1967f8aa511a718fb383a96cdf500b41755a1"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"4bf40d6e7825cc3f1b465944b2a6536f6c959979","bytes":349,"sha256":"5fef2733308733afeea838f7edea7f0bcdbaa3b44148a1a36478ac719936cf1c"},"activation_receipt":{"git_blob":"648678119768f85f38b6784c7630dcebbcb3ad89","bytes":4823,"sha256":"4000b5661ffdbb5f6b8363295529c4ca02f45415150c3e76d774ceef78c66843"},"initial_stage_checkpoint":"ca4462d51a299246bc5b7ade12570d35508683ce","initial_stage_readback":{"git_blob":"cdd61922caa7e2468617020b835f013302d5c7dc","bytes":7883,"sha256":"4ae296a8c3c8c612c6c473b2b34d54103d048c715269d04f78063c3342fb2f9c"},"first_failure_actual_parent":"3224640daa93eb84b2ab8f4abde696312d94cd32","actual_activation_parent":"5cd543ebca036632f84377b02bbb2fac254fad80","actual_parent_checks":[{"name":"controller","path":"research/checkpoints/494839-finite196-native30/CONTROLLER.py","pin":{"git_blob":"080c8d5a6b85a9a93c499ae7c1eb1bb683bd85dd","bytes":367131,"sha256":"2cde231693ad358abebb110798f26f3e161552a9b0db84797230f63c25c2f164"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native30/MANIFEST.json","pin":{"git_blob":"69699e1b2e12e88fd999080a7e7d4d31b80b184a","bytes":120984,"sha256":"9828517b78476026e5fd6665efa622f7dc4583ed969d8b422544624cc22b439c"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native30-once.yml","pin":{"git_blob":"b9b3f8e6c2405a26148b01ef7c62a544bb6ede6b","bytes":2733,"sha256":"ef3e2da2c9dddfb8e88f06567494522b441f3a4d7363005dec49b53c4879974d"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native30/PEER.json","pin":{"git_blob":"c75f9a09fed7378cf8b6d31bd4dfc54eade3cba7","bytes":7183,"sha256":"605bd9fd6e2fdac6607e789056c832d0168be96c84c853a74eda39e30ce25030"}},{"name":"release","path":"research/checkpoints/494839-finite196-native30/ROOT_RELEASE.json","pin":{"git_blob":"91eb20a9118753d365a23bc8cc52a170e5a4ec43","bytes":7906,"sha256":"131fe41c33fea6e087138f523b89dd6dd2822a54173e84ce87713a847a301186"}},{"activation_absent":true}],"qualification":"The first publisher call stopped at a read-only controller content fetch before any activation, tree, commit or ref creation. Root then read and hash-matched all five immutable files at that same first parent. The unchanged second publisher checked the five exact controls and absent activation at the later actual parent, then created the sole original native activation. Initial checkpoint and actual activation parent remain separately identified; no compiler replay occurred."},"current_native31_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"publication_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"initial_stage_checkpoint":"23dcbffd5b3de3e038ceca60e449f0ba292ea38e","initial_stage_readback":{"git_blob":"f18073170a15a216425a56a6f2bf4ae57d5e65cc","bytes":26707,"sha256":"053a6266c5c2c86e7db1918480f5bab71d770c7f836a7ee900238b765d8eb730"},"actual_activation_parent":"93bdab2b34b7ec889b3dabe8779c705158588d4c","actual_activation_head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"a3b48cc28ed214a23275fddcde282fe42af21195","bytes":5163,"sha256":"e57a9105aa9904dd3eced8feb519c15f59abbaafe277a7f3b31543ededfc76a0"},"returned_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native31/CONTROLLER.py","pin":{"git_blob":"c8d5a19d878a664e0b3cf0c8098a637ac1cf438e","bytes":411837,"sha256":"fb5e7f9fb6821017af4d48fd73bf8cfda9aeec5852e46cf66ec02211f8884f61"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native31/MANIFEST.json","pin":{"git_blob":"d85672c468e9d4b87161de53412ac6f2f623ad35","bytes":120195,"sha256":"a7b1ddb08eded3f35691b91f8d4dff7d3d2f07b7eb69f1bc4a2b5920b5c31393"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native31-once.yml","pin":{"git_blob":"c55ae459f4e1287297116a4c14131a1006652bae","bytes":2733,"sha256":"79fdf9c100d9fb6e0b33b62a06f0caa03e87981088c49800c560f90e7a3b504a"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native31/PEER.json","pin":{"git_blob":"87f962ccaf87a9ca34d550f3abaee6c74d3c4b0d","bytes":10607,"sha256":"c5a9c541acdac64f4bc8f32edf0da6bbc6b4ac6a408c268ee452afb703064b7c"}},{"name":"release","path":"research/checkpoints/494839-finite196-native31/ROOT_RELEASE.json","pin":{"git_blob":"b34badb2d08fe04ab679816a3bc011b14215a32e","bytes":8025,"sha256":"b0b72286643c25815ddfa05284eddefa0dc1f36bf01222c66b0f41db5893ea6b"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP743 and the later actual activation parent remain separately identified. No publication failure, retry or second publisher call is inferred."},"actual_summary":{"observer_comparisons":915,"observer_peer_comparisons":233,"member_count":71,"unique_members":63,"total_member_bytes":4478364,"utf8_members":63,"binary_members":8,"admission_candidate_indices":[0,1,2,3],"consumed_indices":[0,1,2,3,4],"rejected_indices":[4],"uninvoked_indices":[],"statuses":["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"public_types":5,"ordered_audits":4,"new_object_bytes":3870288}};
function buildFinite196Native31Adoption(input){
  const B=NATIVE31_ADOPTION_BINDINGS;
  const require=(ok,label)=>{if(!ok)throw Error("Native31 adoption input: "+label);};
  const exact=(a,b,label)=>require(equal(a,b),label);
  const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
  require(pinOK(B.observer_peer),"final Root observer peer is bound");
  for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback","observer_receipt"])require(pinOK(B.actual_evidence[k]),"final actual evidence pin "+k);
  for(const k of ["physical_commit","raw_tree"])require(typeof B.actual_evidence[k]==="string"&&/^[0-9a-f]{40}$/.test(B.actual_evidence[k]),"final actual evidence identity "+k);
  const copy=v=>JSON.parse(JSON.stringify(v));
  const read=(d,label,expected)=>{
    require(d&&typeof d.raw==="string"&&pinOK(d.pin),label+" full document");
    exact(textPin(d.raw),d.pin,label+" whole-byte pin");
    if(expected)exact(d.pin,expected,label+" immutable authority");
    return JSON.parse(d.raw);
  };
  const wrap=data=>{const raw=JSON.stringify(data,null,2)+"\n";return{pin:textPin(raw),raw,data};};
  require(input&&input.schema==="P196_FINITE196_NATIVE31_ADOPTION_BUILDER_INPUT_V1","exact input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete documents");
  const plan=read(D.plan,"plan",B.plan);
  const prior=read(D.prior_providers,"prior185",B.prior_providers);
  const ledger=read(D.prior_consumption,"prior1114",B.prior_consumption);
  const priorAdoption=read(D.prior_adoption,"prior Native30 complete adoption",B.prior_adoption);
  const obs=read(D.observation,"Root actual observation",B.actual_evidence.observation);
  const observedInput=read(D.observer_input,"Root actual observer input",B.actual_evidence.observer_input);
  const rawReadback=read(D.member_readback,"complete current-member readback",B.actual_evidence.member_readback);
  const rb={...rawReadback,members:rawReadback.checks,file_count:rawReadback.members,physical_checkpoint:rawReadback.checkpoint.commit};
  const physicalReadback=read(D.physical_stage_readback,"physical original-member placement readback",B.actual_evidence.physical_stage_readback);
  const observerReceipt=read(D.observer_receipt,"Root actual observer receipt",B.actual_evidence.observer_receipt);
  const priorObserverHistory=read(D.prior_observer_error_history,"prior Native16 Root host-error history",B.prior_native16_observer_history.error_history);
  exact([priorObserverHistory.schema,priorObserverHistory.status,priorObserverHistory.first_invocation,priorObserverHistory.native_or_original_replays],["P196_NATIVE16_ROOT_OBSERVER_HOST_ERROR_V1","UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE",1,0],"prior Native16 failed serialization history");
  exact([priorObserverHistory.observer,priorObserverHistory.plan,priorObserverHistory.input],[B.prior_native16_observer_history.observer,B.prior_native16_observer_history.plan,B.prior_native16_observer_history.input],"prior Native16 reviewed observer and actual input");
  exact(priorObserverHistory.invalid_serialization,B.prior_native16_observer_execution.invalid_serialization,"prior invalid serialization retained separately");
  require(!equal(priorObserverHistory.invalid_serialization,D.observation.pin),"prior invalid serialization cannot be current evidence");
  exact(priorAdoption.prior_native16_observer_execution,B.prior_native16_observer_execution,"prior Native16 exact adopted invocation accounting");
  exact([B.prior_native16_observer_execution.actual_observer_invocations,B.prior_native16_observer_execution.complete_results,B.prior_native16_observer_execution.original_job_log_requests],[2,1,1],"truthful prior Native16 two invocations and one retained result");
  exact(plan.prior_actual_authority.prior_native16_observer_error_history,B.prior_native16_observer_history.error_history,"plan retains prior Native16 error history");
  exact(plan.prior_actual_authority.prior_native16_ratification,B.prior_native16_observer_history.ratification,"plan retains prior Native16 ratification");
  exact([B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.original_job_log_requests],[1,1,1],"separately Root-bound current Native31 invocation accounting");
  exact(priorAdoption.prior_native17_observer_execution,B.prior_native17_observer_execution,"prior Native17 exact adopted invocation accounting");
  exact([B.prior_native17_observer_execution.actual_observer_invocations,B.prior_native17_observer_execution.complete_results,B.prior_native17_observer_execution.original_job_log_requests],[1,1,1],"prior Native17 one awaited observation and one retained result");
  exact(priorAdoption.prior_native16_observer_error_history,B.prior_native16_observer_history.error_history,"prior adoption retains exact Native16 host-error history");
  exact(priorAdoption.prior_native16_ratification,B.prior_native16_observer_history.ratification,"prior adoption retains exact Native16 ratification");
  exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native30 adoption");
  exact(plan.prior_actual_authority.ratification,B.prior_native30_ratification,"plan immediate Native30 ratification");
  exact(priorAdoption.prior_native18_observer_execution,B.prior_native18_observer_execution,"prior Native18 exact adopted invocation accounting");
  exact([B.prior_native18_observer_execution.actual_observer_invocations,B.prior_native18_observer_execution.complete_results,B.prior_native18_observer_execution.original_job_log_requests],[1,1,1],"prior Native18 one awaited observation and one retained result");
  exact(priorAdoption.prior_native17_ratification,B.prior_native17_ratification,"prior adoption retains exact Native17 ratification");
  exact(plan.prior_actual_authority.prior_native17_ratification,B.prior_native17_ratification,"plan retains Native17 ratification");
  exact(priorAdoption.prior_native19_observer_execution,B.prior_native19_observer_execution,"prior Native19 exact adopted invocation accounting");
  exact([B.prior_native19_observer_execution.actual_observer_invocations,B.prior_native19_observer_execution.complete_results,B.prior_native19_observer_execution.original_job_log_requests],[1,1,1],"prior Native19 one awaited observation and one retained result");
  exact(priorAdoption.prior_native18_ratification,B.prior_native18_ratification,"prior adoption retains exact Native18 ratification");
  exact(plan.prior_actual_authority.prior_native18_ratification,B.prior_native18_ratification,"plan retains Native18 ratification");
  exact(priorAdoption.prior_native20_observer_execution,B.prior_native20_observer_execution,"prior Native20 exact adopted invocation accounting");
  exact([B.prior_native20_observer_execution.actual_observer_invocations,B.prior_native20_observer_execution.complete_results,B.prior_native20_observer_execution.original_job_log_requests],[1,1,1],"prior Native20 one awaited observation and one retained result");
  exact(priorAdoption.prior_native19_ratification,B.prior_native19_ratification,"prior adoption retains exact Native19 ratification");
  exact(plan.prior_actual_authority.prior_native19_ratification,B.prior_native19_ratification,"plan retains Native19 ratification");
  exact(priorAdoption.prior_native21_observer_execution,B.prior_native21_observer_execution,"prior Native21 exact adopted invocation accounting");
  exact([B.prior_native21_observer_execution.actual_observer_invocations,B.prior_native21_observer_execution.complete_results,B.prior_native21_observer_execution.original_job_log_requests],[1,1,1],"prior Native21 one awaited observation and one retained result");
  exact(priorAdoption.prior_native20_ratification,B.prior_native20_ratification,"prior adoption retains exact Native20 ratification");
  exact(plan.prior_actual_authority.prior_native20_ratification,B.prior_native20_ratification,"plan retains Native20 ratification");
  exact(priorAdoption.prior_native22_observer_execution,B.prior_native22_observer_execution,"prior Native22 exact adopted invocation accounting");
  exact([B.prior_native22_observer_execution.actual_observer_invocations,B.prior_native22_observer_execution.complete_results,B.prior_native22_observer_execution.original_job_log_requests],[1,1,1],"prior Native22 one awaited observation and one retained result");
  exact(priorAdoption.prior_native21_ratification,B.prior_native21_ratification,"prior adoption retains exact Native21 ratification");
  exact(plan.prior_actual_authority.prior_native21_ratification,B.prior_native21_ratification,"plan retains Native21 ratification");
  exact(priorAdoption.prior_native23_observer_execution,B.prior_native23_observer_execution,"prior Native23 exact adopted invocation accounting");
  exact([B.prior_native23_observer_execution.actual_observer_invocations,B.prior_native23_observer_execution.complete_results,B.prior_native23_observer_execution.original_job_log_requests],[1,1,1],"prior Native23 one awaited observation and one retained result");
  exact(priorAdoption.prior_native22_ratification,B.prior_native22_ratification,"prior adoption retains exact Native22 ratification");
  exact(plan.prior_actual_authority.prior_native22_ratification,B.prior_native22_ratification,"plan retains Native22 ratification");
  exact(plan.prior_actual_authority.native23_publication_history,B.prior_native23_publication_history,"exact prior Native23 publication history");
  exact([B.prior_native23_publication_history.publisher_invocations,B.prior_native23_publication_history.actual_native_activations],[2,1],"prior publisher2 produced one actual native activation");
  const historical26Adoption=read(D.historical_native26_adoption,"historical Native26 complete adoption",B.historical_native26_adoption);
  exact(historical26Adoption.observer_execution,B.prior_native26_observer_execution,"prior Native26 exact adopted observer execution");
  exact([B.prior_native26_observer_execution.actual_observer_invocations,B.prior_native26_observer_execution.complete_results,B.prior_native26_observer_execution.original_job_log_requests],[1,1,1],"prior Native26 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native26_data_adopter_history,B.prior_native26_data_adopter_history,"complete prior Native26 data-adopter history");
  exact(plan.prior_actual_authority.native26_publication_history,B.prior_native26_publication_history,"complete prior Native26 publication history");
  exact([historical26Adoption.source_and_type_admissions.length,historical26Adoption.consumed.length,historical26Adoption.rejected_sources.length,historical26Adoption.uninvoked.length],[4,5,1,0],"prior Native26 complete mixed partition");
  exact(historical26Adoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"prior Native26 complete dispositions");
  exact(historical26Adoption.source_and_type_admissions.map(r=>r.source.git_blob),["e4984ca008c12ff45ba913302fcaa36e6c156449","42ae994aa147bee5ef5730fd82082eef60972294","d3261c226a98fb0c1a1a4e09a1bc4924023759e8","a9b44d775da373fc12a97b6cd97746e72bda79ff"],"prior Native26 four admitted identities");
  exact(historical26Adoption.rejected_sources.map(r=>r.source.git_blob),["69887b64608e4b069a988865ddf80beb6555bfc6"],"prior Native26 exact rejected Signs source");
  exact(historical26Adoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false]],"prior Native26 rejection consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(historical26Adoption[k],[],"prior Native26 explicit empty scope "+k);
  const historical26Ratification=read(D.historical_native26_ratification,"prior Native26 actual ratification",B.prior_native26_ratification);
  exact([historical26Ratification.providers,historical26Ratification.current,historical26Ratification.adoption],[plan.baseline.actual168,plan.baseline.current1089,B.historical_native26_adoption],"actual168/current1089 historical authority");
  exact(historical26Ratification.prior,B.prior_native25_zero_entry_history.unchanged_authority,"prior Native26 retains actual Native24 authority");
  exact([historical26Ratification.execution.actual_observer_invocations,historical26Ratification.execution.complete_observer_results,historical26Ratification.execution.original_log_requests,historical26Ratification.execution.actual_adopter_invocations,historical26Ratification.execution.complete_adopter_results,historical26Ratification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native26 exact original and data execution");
  exact(historical26Ratification.adopter_actual_receipt,B.prior_native26_data_adopter_history.receipt,"exact prior Native26 actual data receipt");
  exact(historical26Adoption.prior_native24_data_adopter_history,B.prior_native24_data_adopter_history,"prior Native26 retains complete Native24 reset history");
  exact(historical26Adoption.prior_native25_zero_entry_history,B.prior_native25_zero_entry_history,"prior Native26 retains separate Native25 zero-entry");
  const historical27Adoption=read(D.historical_native27_adoption,"historical Native27 complete adoption",B.historical_native27_adoption);
  exact(historical27Adoption.observer_execution,B.prior_native27_observer_execution,"prior Native27 exact adopted observer execution");
  exact([B.prior_native27_observer_execution.actual_observer_invocations,B.prior_native27_observer_execution.complete_results,B.prior_native27_observer_execution.original_job_log_requests],[1,1,1],"prior Native27 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native27_data_adopter_history,B.prior_native27_data_adopter_history,"complete prior Native27 data-adopter history");
  exact(plan.prior_actual_authority.native27_publication_history,B.prior_native27_publication_history,"complete prior Native27 publication history");
  exact([historical27Adoption.source_and_type_admissions.length,historical27Adoption.consumed.length,historical27Adoption.rejected_sources.length,historical27Adoption.uninvoked.length],[3,4,1,1],"prior Native27 complete mixed partition");
  exact(historical27Adoption.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","EXPLICIT_UNINVOKED"],"prior Native27 complete dispositions");
  exact(historical27Adoption.source_and_type_admissions.map(r=>r.source.git_blob),["511b0da2039b0bb75d51814f2e0d31b580a5f35c","d83b64ee14302055639f6e2f147ddce0e01bb6e2","9340619790e1cdbead5e2d1c18c1e87ffa98f11c"],"prior Native27 exact three admitted identities");
  exact(historical27Adoption.rejected_sources.map(r=>r.source.git_blob),["ec32c0075cc2da812b81087db9402b06e21011af"],"prior Native27 exact rejected Seam source");
  exact(historical27Adoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false]],"prior Native27 rejection consumed without admission");
  exact(historical27Adoption.uninvoked.map(r=>[r.source.git_blob,r.consumed]),[["e9cda34197736ec48c1602dbd34ed7c94abd3dcb",false]],"prior Native27 predecessor explicitly uninvoked");
  for(const k of ["unresolved_sources","no_source_entry"])exact(historical27Adoption[k],[],"prior Native27 explicit empty scope "+k);
  const historical27Ratification=read(D.historical_native27_ratification,"prior Native27 actual ratification",B.prior_native27_ratification);
  exact([historical27Ratification.providers,historical27Ratification.current,historical27Ratification.adoption],[plan.baseline.actual171,plan.baseline.current1093,B.historical_native27_adoption],"actual171/current1093 historical authority");
  exact(historical27Ratification.prior,{providers:plan.baseline.actual168,current:plan.baseline.current1089,adoption:B.historical_native26_adoption,ratification:B.prior_native26_ratification},"prior Native27 retains exact Native26 authority");
  exact([historical27Ratification.execution.actual_observer_invocations,historical27Ratification.execution.complete_observer_results,historical27Ratification.execution.original_log_requests,historical27Ratification.execution.actual_adopter_invocations,historical27Ratification.execution.complete_adopter_results,historical27Ratification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native27 exact original and data execution");
  exact(historical27Ratification.adopter_actual_receipt,B.prior_native27_data_adopter_history.receipt,"exact prior Native27 actual data receipt");
  const historical27DataReceipt=read(D.historical_native27_data_adopter_receipt,"prior Native27 actual data receipt",B.prior_native27_data_adopter_history.receipt);
  exact([historical27DataReceipt.schema,historical27DataReceipt.status],["P196_FINITE196_NATIVE27_ROOT_ACTUAL_ADOPTER_RECEIPT_V1","ONE_COMPLETE_ACTUAL_DATA_ONLY_RESULT_SAVED"],"prior Native27 exact data receipt schema");
  exact(historical27DataReceipt.output_documents,{adoption:B.historical_native27_adoption,current:plan.baseline.current1093,providers:plan.baseline.actual171},"prior Native27 actual output document pins");
  exact([historical27DataReceipt.actual_adopter_invocations,historical27DataReceipt.complete_adopter_results,historical27DataReceipt.distinct_adopter_results],[1,1,1],"prior Native27 data evaluations1 completions1 distinct1");
  exact([historical27DataReceipt.actual_observer_replays,historical27DataReceipt.native_or_provider_replays,historical27DataReceipt.original_endpoint_requests,historical27DataReceipt.ref_actions],[0,0,0,0],"prior Native27 no original or native replay");
  for(const k of ["prior_native26_observer_execution","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native24_data_adopter_history","prior_native25_zero_entry_history"])exact(historical27Adoption[k],B[k],"prior Native27 retained history "+k);
  const historical28Adoption=read(D.historical_native28_adoption,"historical Native28 complete adoption",B.historical_native28_adoption);
  exact(historical28Adoption.observer_execution,B.prior_native28_observer_execution,"prior Native28 exact adopted observer execution");
  exact([B.prior_native28_observer_execution.actual_observer_invocations,B.prior_native28_observer_execution.complete_results,B.prior_native28_observer_execution.original_job_log_requests],[1,1,1],"prior Native28 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native28_data_adopter_history,B.prior_native28_data_adopter_history,"complete prior Native28 data-adopter history");
  exact(plan.prior_actual_authority.native28_publication_history,B.prior_native28_publication_history,"complete prior Native28 publication history");
  exact([historical28Adoption.source_and_type_admissions.length,historical28Adoption.consumed.length,historical28Adoption.rejected_sources.length,historical28Adoption.uninvoked.length],[2,6,4,0],"prior Native28 complete mixed partition");
  exact(historical28Adoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native28 complete dispositions");
  exact(historical28Adoption.source_and_type_admissions.map(r=>r.source.git_blob),["c1c44b2bbc66334e1d9c197ab8feea5ee9f4b84c","1f68aee102f7a7c3d552bfda2a1feb42135fb7d8"],"prior Native28 exact two admitted identities");
  exact(historical28Adoption.rejected_sources.map(r=>r.source.git_blob),["c9eb9ddf6b9bd02b2ec4041dd475eb4f660c1b85","a5f3e3a1314b54de4ed3019d5c373a7847b8607a","9a7409aa62fba779b23b69220bc9e69917a811c8","613616b29c9dc7ad944b621a1d1eb85c39612791"],"prior Native28 exact four rejected identities");
  exact(historical28Adoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false],[true,false],[true,false],[true,false]],"prior Native28 rejections consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(historical28Adoption[k],[],"prior Native28 explicit empty scope "+k);
  const historical28Ratification=read(D.historical_native28_ratification,"prior Native28 actual ratification",B.prior_native28_ratification);
  exact([historical28Ratification.schema,historical28Ratification.status],["P196_NATIVE28_ROOT_ACTUAL_RATIFICATION_V1","ROOT_ADOPTED_EXACT_NATIVE28_SOURCE_AND_IMPORTED_TYPES"],"prior Native28 exact ratification schema");
  exact([historical28Ratification.providers,historical28Ratification.current,historical28Ratification.adoption],[plan.baseline.actual173,plan.baseline.current1099,B.historical_native28_adoption],"actual173/current1099 historical authority");
  exact(historical28Ratification.prior,{providers:plan.baseline.actual171,current:plan.baseline.current1093,adoption:B.historical_native27_adoption,ratification:B.prior_native27_ratification},"prior Native28 retains exact Native27 authority");
  exact([historical28Ratification.execution.actual_observer_invocations,historical28Ratification.execution.complete_observer_results,historical28Ratification.execution.original_log_requests,historical28Ratification.execution.actual_adopter_invocations,historical28Ratification.execution.complete_adopter_results,historical28Ratification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native28 exact original and data execution");
  exact([historical28Ratification.execution.actual_native_activations,historical28Ratification.execution.publisher_invocations,historical28Ratification.execution.prior_provider_or_type_replays,historical28Ratification.execution.old_original_endpoint_requests],[1,1,0,0],"prior Native28 original publication without replay");
  exact(historical28Ratification.adopter_actual_receipt,B.prior_native28_data_adopter_history.receipt,"exact prior Native28 actual data receipt");
  const historical28DataReceipt=read(D.historical_native28_data_adopter_receipt,"prior Native28 actual data receipt",B.prior_native28_data_adopter_history.receipt);
  exact([historical28DataReceipt.schema,historical28DataReceipt.status],["P196_FINITE196_NATIVE28_ACTUAL_DATA_ADOPTER_RECEIPT_V1","ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED"],"prior Native28 exact data receipt schema");
  exact(historical28DataReceipt.documents,{adoption:B.historical_native28_adoption,current:plan.baseline.current1099,providers:plan.baseline.actual173},"prior Native28 actual output document pins");
  exact([historical28DataReceipt.actual_adopter_invocations,historical28DataReceipt.complete_adopter_results,historical28DataReceipt.distinct_adopter_results],[1,1,1],"prior Native28 data evaluations1 completions1 distinct1");
  exact([historical28DataReceipt.original_log_requests,historical28DataReceipt.actual_observer_invocations,historical28DataReceipt.complete_observer_results,historical28DataReceipt.actual_native_activations,historical28DataReceipt.publisher_invocations],[1,1,1,1,1],"prior Native28 actual publication and observation");
  exact([historical28DataReceipt.prior_provider_or_type_replays,historical28DataReceipt.old_original_endpoint_requests],[0,0],"prior Native28 no prior proof or original replay");
  for(const k of ["prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native26_observer_execution","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native24_data_adopter_history","prior_native25_zero_entry_history"])exact(historical28Adoption[k],B[k],"prior Native28 retained history "+k);
  const historical29Adoption=read(D.historical_native29_adoption,"historical Native29 complete adoption",B.historical_native29_adoption);
  exact(historical29Adoption.observer_execution,B.prior_native29_observer_execution,"prior Native29 exact adopted observer execution");
  exact([B.prior_native29_observer_execution.actual_observer_invocations,B.prior_native29_observer_execution.complete_results,B.prior_native29_observer_execution.original_job_log_requests],[1,1,1],"prior Native29 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native29_data_adopter_history,B.prior_native29_data_adopter_history,"complete prior Native29 data-adopter history");
  exact(plan.prior_actual_authority.native29_publication_history,B.prior_native29_publication_history,"complete prior Native29 publication history");
  exact([historical29Adoption.source_and_type_admissions.length,historical29Adoption.consumed.length,historical29Adoption.rejected_sources.length,historical29Adoption.uninvoked.length],[7,9,2,1],"prior Native29 complete mixed partition");
  exact(historical29Adoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native29 complete dispositions");
  exact(historical29Adoption.source_and_type_admissions.map(r=>r.source.git_blob),["e48bde8b4ba1cd3d15add34eb86889c38898f02d","939313e04a102ad7d76d6c7d76b9b283e76e49db","f709805e0c5bf779276391cf5b35571d8cdecd94","74a96a42ab74391cc303f2ab0869788de7a92204","0b5c0822b91ce1d8b35a47242977680d472f82bd","30d268257dc1c971bae0cd8a1326458c13ee8b71","8e29c5be0ab2051a632d257efe03223097068720"],"prior Native29 exact seven admitted identities");
  exact(historical29Adoption.rejected_sources.map(r=>r.source.git_blob),["b30e31c1ff1d2a58d58ba6e2d04487cbcf16734e","80b31d6872bf63886e3de39403cc718832f55894"],"prior Native29 exact two rejected identities");
  exact(historical29Adoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false],[true,false]],"prior Native29 rejections consumed without admission");
  exact(historical29Adoption.uninvoked.map(r=>[r.source.git_blob,r.consumed]),[["ce0747f45823585b762f66f67fe0fa60e849d3e5",false]],"prior Native29 FlatDebt explicitly uninvoked");
  for(const k of ["unresolved_sources","no_source_entry"])exact(historical29Adoption[k],[],"prior Native29 explicit empty scope "+k);
  const historical29Ratification=read(D.historical_native29_ratification,"prior Native29 actual ratification",B.prior_native29_ratification);
  exact([historical29Ratification.schema,historical29Ratification.status],["P196_NATIVE29_ROOT_ACTUAL_RATIFICATION_V1","ROOT_ADOPTED_EXACT_NATIVE29_SOURCE_AND_IMPORTED_TYPES"],"prior Native29 exact ratification schema");
  exact([historical29Ratification.providers,historical29Ratification.current,historical29Ratification.adoption],[plan.baseline.actual180,plan.baseline.current1108,B.historical_native29_adoption],"actual180/current1108 historical authority");
  exact(historical29Ratification.prior,{providers:plan.baseline.actual173,current:plan.baseline.current1099,adoption:B.historical_native28_adoption,ratification:B.prior_native28_ratification},"prior Native29 retains exact Native28 authority");
  exact([historical29Ratification.execution.actual_observer_invocations,historical29Ratification.execution.complete_observer_results,historical29Ratification.execution.original_log_requests,historical29Ratification.execution.actual_adopter_invocations,historical29Ratification.execution.complete_adopter_results,historical29Ratification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native29 exact original and data execution");
  exact([historical29Ratification.execution.actual_native_activations,historical29Ratification.execution.publisher_invocations,historical29Ratification.execution.prior_provider_or_type_replays,historical29Ratification.execution.old_original_endpoint_requests],[1,2,0,0],"prior Native29 original publication2 native1 without replay");
  exact(historical29Ratification.current_publication_history,B.prior_native29_publication_history,"prior Native29 complete two-call publication history");
  exact(historical29Ratification.adopter_actual_receipt,B.prior_native29_data_adopter_history.receipt,"exact prior Native29 actual data receipt");
  const historical29DataReceipt=read(D.historical_native29_data_adopter_receipt,"prior Native29 actual data receipt",B.prior_native29_data_adopter_history.receipt);
  exact([historical29DataReceipt.schema,historical29DataReceipt.status],["P196_FINITE196_NATIVE29_ACTUAL_DATA_ADOPTER_RECEIPT_V1","ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED"],"prior Native29 exact data receipt schema");
  exact(historical29DataReceipt.documents,{adoption:B.historical_native29_adoption,current:plan.baseline.current1108,providers:plan.baseline.actual180},"prior Native29 actual output document pins");
  exact([historical29DataReceipt.actual_adopter_invocations,historical29DataReceipt.complete_adopter_results,historical29DataReceipt.distinct_adopter_results],[1,1,1],"prior Native29 data evaluations1 completions1 distinct1");
  exact([historical29DataReceipt.original_log_requests,historical29DataReceipt.actual_observer_invocations,historical29DataReceipt.complete_observer_results,historical29DataReceipt.actual_native_activations,historical29DataReceipt.publisher_invocations],[1,1,1,1,2],"prior Native29 actual publication and observation");
  exact([historical29DataReceipt.prior_provider_or_type_replays,historical29DataReceipt.old_original_endpoint_requests],[0,0],"prior Native29 no prior proof or original replay");
  for(const k of ["prior_native28_observer_execution","prior_native28_ratification","prior_native28_data_adopter_history","prior_native28_publication_history","prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native26_observer_execution","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native24_data_adopter_history","prior_native25_zero_entry_history"])exact(historical29Adoption[k],B[k],"prior Native29 retained history "+k);
  exact(priorAdoption.observer_execution,B.prior_native30_observer_execution,"prior Native30 exact adopted observer execution");
  exact([B.prior_native30_observer_execution.actual_observer_invocations,B.prior_native30_observer_execution.complete_results,B.prior_native30_observer_execution.original_job_log_requests],[1,1,1],"prior Native30 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native30_data_adopter_history,B.prior_native30_data_adopter_history,"complete prior Native30 data-adopter history");
  exact(plan.prior_actual_authority.native30_publication_history,B.prior_native30_publication_history,"complete prior Native30 publication history");
  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[5,6,1,0],"prior Native30 complete mixed partition");
  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"prior Native30 complete dispositions");
  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["c9e0fc4ebdbdf7fc4151ad824d373e84aa0622b5","dad09b674cc4c9ebd9b60251b871879f899015b6","ce0747f45823585b762f66f67fe0fa60e849d3e5","d0ff1b610fded5c099c84026e7e4308395bed775","22a61e6246bb12d80434616df19055771565dbe8"],"prior Native30 exact five admitted identities");
  exact(priorAdoption.rejected_sources.map(r=>r.source.git_blob),["adc8de67a078a124321c3095df77c30deb9b2f35"],"prior Native30 exact rejected RightAlias identity");
  exact(priorAdoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false]],"prior Native30 rejection consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native30 explicit empty scope "+k);
  const priorRatification=read(D.prior_ratification,"prior Native30 actual ratification",B.prior_native30_ratification);
  exact([priorRatification.schema,priorRatification.status],["P196_NATIVE30_ROOT_ACTUAL_RATIFICATION_V1","ROOT_ADOPTED_EXACT_NATIVE30_SOURCE_AND_IMPORTED_TYPES"],"prior Native30 exact ratification schema");
  exact([priorRatification.providers,priorRatification.current,priorRatification.adoption],[B.prior_providers,B.prior_consumption,B.prior_adoption],"actual185/current1114 immediate authority");
  exact(priorRatification.prior,{providers:plan.baseline.actual180,current:plan.baseline.current1108,adoption:B.historical_native29_adoption,ratification:B.prior_native29_ratification},"prior Native30 retains exact Native29 authority");
  exact([priorRatification.execution.actual_observer_invocations,priorRatification.execution.complete_observer_results,priorRatification.execution.original_log_requests,priorRatification.execution.actual_adopter_invocations,priorRatification.execution.complete_adopter_results,priorRatification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native30 exact original and data execution");
  exact([priorRatification.execution.actual_native_activations,priorRatification.execution.publisher_invocations,priorRatification.execution.prior_provider_or_type_replays,priorRatification.execution.old_original_endpoint_requests],[1,2,0,0],"prior Native30 original publication2 native1 without replay");
  exact(priorRatification.current_publication_history,B.prior_native30_publication_history,"prior Native30 complete two-call publication history");
  exact(priorRatification.adopter_actual_receipt,B.prior_native30_data_adopter_history.receipt,"exact prior Native30 actual data receipt");
  const priorDataReceipt=read(D.prior_data_adopter_receipt,"prior Native30 actual data receipt",B.prior_native30_data_adopter_history.receipt);
  exact([priorDataReceipt.schema,priorDataReceipt.status],["P196_FINITE196_NATIVE30_ACTUAL_DATA_ADOPTER_RECEIPT_V1","ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED"],"prior Native30 exact data receipt schema");
  exact(priorDataReceipt.documents,{adoption:B.prior_adoption,current:B.prior_consumption,providers:B.prior_providers},"prior Native30 actual output document pins");
  exact([priorDataReceipt.actual_adopter_invocations,priorDataReceipt.complete_adopter_results,priorDataReceipt.distinct_adopter_results],[1,1,1],"prior Native30 data evaluations1 completions1 distinct1");
  exact([priorDataReceipt.original_log_requests,priorDataReceipt.actual_observer_invocations,priorDataReceipt.complete_observer_results,priorDataReceipt.actual_native_activations,priorDataReceipt.publisher_invocations],[1,1,1,1,2],"prior Native30 actual publication and observation");
  exact([priorDataReceipt.prior_provider_or_type_replays,priorDataReceipt.old_original_endpoint_requests],[0,0],"prior Native30 no prior proof or original replay");
  for(const k of ["prior_native29_observer_execution","prior_native29_ratification","prior_native29_data_adopter_history","prior_native29_publication_history","prior_native28_observer_execution","prior_native28_ratification","prior_native28_data_adopter_history","prior_native28_publication_history","prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native26_observer_execution","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native24_data_adopter_history","prior_native25_zero_entry_history"])exact(priorAdoption[k],B[k],"prior Native30 retained history "+k);
  exact([priorAdoption.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0),priorAdoption.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],[13,13],"prior Native30 complete type and audit counts");
  const historical24Adoption=read(D.historical_native24_adoption,"historical Native24 complete adoption",B.historical_native24_adoption);
  exact(historical24Adoption.observer_execution,B.prior_native24_observer_execution,"prior Native24 actual observer accounting");
  exact([B.prior_native24_observer_execution.actual_observer_invocations,B.prior_native24_observer_execution.complete_results,B.prior_native24_observer_execution.original_job_log_requests],[1,1,1],"prior Native24 observer1 complete1 log1");
  exact(historical24Adoption.prior_native23_ratification,B.prior_native23_ratification,"prior adoption retains Native23 ratification");
  exact(plan.prior_actual_authority.prior_native23_ratification,B.prior_native23_ratification,"plan retains Native23 ratification");
  exact([historical24Adoption.source_and_type_admissions.length,historical24Adoption.consumed.length,historical24Adoption.rejected_sources.length,historical24Adoption.uninvoked.length],[1,4,3,0],"prior Native24 exact mixed partition");
  exact(historical24Adoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED"],"prior Native24 complete dispositions");
  exact(historical24Adoption.source_and_type_admissions.map(r=>r.source.git_blob),["2a6e81d68cf0830792e3fa01eceb6ca6070f31b2"],"prior admitted corrected TwoCell identity");
  exact(historical24Adoption.rejected_sources.map(r=>r.source.git_blob),["7306761cdae65e079bc0203e9b3bd061a3b507ac","13ab85e2c86bdb66b610ec7eefcd2ca73f5b729b","f84c7f76c4ba5540df6233a7065c850de3df869e"],"prior three rejected original identities");
  exact(historical24Adoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false],[true,false],[true,false]],"prior source rejects consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(historical24Adoption[k],[],"prior Native24 explicit empty scope "+k);
  const historical24Ratification=read(D.historical_native24_ratification,"prior Native24 actual ratification",B.prior_native24_ratification);
  exact([historical24Ratification.providers,historical24Ratification.current,historical24Ratification.adoption],[B.prior_native25_zero_entry_history.unchanged_authority.providers,B.prior_native25_zero_entry_history.unchanged_authority.current,B.historical_native24_adoption],"actual164/current1084 unchanged authority");
  exact(plan.prior_actual_authority.native24_data_adopter_history,B.prior_native24_data_adopter_history,"plan retains exact Native24 reset recovery");
  exact(plan.prior_actual_authority.native24_publication_history,B.prior_native24_publication_history,"prior Native24 publication origin preserved");
  exact(historical24Ratification.execution,B.prior_native24_data_adopter_history.execution,"complete actual Native24 execution schema");
  exact([historical24Ratification.execution.actual_adopter_invocations,historical24Ratification.execution.complete_adopter_results,historical24Ratification.execution.distinct_adopter_results],[2,2,1],"Native24 data evaluations2 completions2 one distinct result");
  exact([historical24Ratification.adopter_actual_receipt,historical24Ratification.adopter_host_reset_history],[B.prior_native24_data_adopter_history.receipt,B.prior_native24_data_adopter_history.resolved_history],"exact resolved recovery custody");
  const recoveryHistory=read(D.prior_data_adopter_history,"resolved Native24 data-only recovery history",B.prior_native24_data_adopter_history.resolved_history);
  exact([recoveryHistory.total_data_builder_evaluations,recoveryHistory.completed_data_builder_evaluations,recoveryHistory.distinct_immutable_results,recoveryHistory.prior_result_whole_blob_present_before_recovery_write],[2,2,1,true],"truthful recovered original completed result");
  exact(recoveryHistory.initial_history,B.prior_native24_data_adopter_history.initial_uncertainty,"retained initial uncertainty record");
  const zero25=read(D.prior_zero_entry_closure,"Root Native25 zero-source-entry closure",B.prior_native25_zero_entry_history.closure);
  exact(plan.prior_actual_authority.native25_zero_entry_history,B.prior_native25_zero_entry_history,"separate Native25 zero-entry plan history");
  exact([zero25.schema,zero25.status,zero25.findings],["P196_NATIVE25_ROOT_ZERO_ENTRY_CLOSURE_V1","ROOT_CLOSED_ORIGINAL_TRANSPORT_FAILURE_ZERO_SOURCE_ENTRY",[]],"closed Native25 transport failure only");
  exact(zero25.counts,B.prior_native25_zero_entry_history.counts,"Native25 exact zero-entry counts");
  exact([zero25.counts.selected_sources,zero25.counts.consumed_sources,zero25.counts.source_compiler_invocations,zero25.counts.imported_type_compiler_invocations,zero25.counts.admitted_sources,zero25.counts.rejected_sources,zero25.counts.explicit_uninvoked_sources],[5,0,0,0,0,0,5],"no Native25 compilation consumption or admission");
  exact(zero25.execution,B.prior_native25_zero_entry_history.execution,"separate Native25 execution accounting");
  exact(zero25.execution.actual_adopter_invocations,0,"no Native25 data-adopter mutation");
  exact(zero25.unchanged_authority,B.prior_native25_zero_entry_history.unchanged_authority,"Native25 preserved actual Native24 authority");
  exact(zero25.source_dispositions,B.prior_native25_zero_entry_history.source_dispositions,"exact historical five uninvoked identities of Native25");
  exact(plan.counts,B.expected_counts,"frozen selected counts");
  exact(plan.historical_native11_pre_entry,B.historical_native11_pre_entry,"closed Native11 history only; no admission or consumption");
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy185 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"fixed original origin");
  exact([prior.schema,ledger.schema,priorAdoption.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption],"unchanged baseline schemas");
  exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[185,185,98338896],"actual185 baseline");
  exact(prior.adoption,B.prior_adoption,"baseline original adoption");
  exact(prior.current1114,B.prior_consumption,"baseline consumption authority");
  exact(plan.baseline.actual185,B.prior_providers,"plan baseline185");
  exact(plan.baseline.current1114,B.prior_consumption,"plan baseline1114");
  exact(plan.baseline.native30_adoption,B.prior_adoption,"plan current Native30 admission");
  exact(prior.retained_actual180,plan.baseline.actual180,"literal retained actual180 authority");
  exact(priorAdoption.prior_actual180,prior.retained_actual180,"prior adoption retained actual180");
  exact(plan.baseline.held_base_safety_adoption,B.prior_held_base_safety_adoption,"plan separate held BaseSafety admission");
  exact(priorAdoption.prior_held_base_safety_adoption,B.prior_held_base_safety_adoption,"prior Native24 retained held admission");
  exact(plan.baseline.native12_adoption,B.prior_native12_adoption,"plan retained Native12 authority");
  exact(priorAdoption.prior_native12_adoption,B.prior_native12_adoption,"prior Native24 retained Native12 authority");
  exact(plan.held_base_safety_actual_authority.adoption,B.prior_held_base_safety_adoption,"exact separately qualified source and corrected-type origin");
  exact(plan.held_base_safety_actual_authority.source_consumption_delta,0,"held qualification consumes no additional source");
  require(Array.isArray(ledger.excluded_source_ids)&&ledger.count===1114&&ledger.excluded_source_ids.length===1114&&new Set(ledger.excluded_source_ids).size===1114,"exact unique prior consumption");
  require(Array.isArray(prior.providers)&&new Set(prior.providers.map(r=>r.module)).size===185,"unique prior modules");
  exact(prior.providers.reduce((n,r)=>n+r.object.bytes,0),98338896,"prior object total");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact observed input schema");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){
    const d=observedInput.documents[name];native[name]=read(d,"native "+name);refs[name]=d.pin;
  }
  exact(obs.schema,"P196_FINITE196_NATIVE31_OBSERVATION_V1","observation schema");
  require(["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","VERIFIED_INCOMPLETE_NATIVE_OUTPUT","VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"].includes(obs.status),"verified observation status");
  exact(obs.findings,[],"no observation findings");
  require(Array.isArray(obs.checks)&&obs.checks.length>0&&obs.checks.every(r=>r.pass===true)&&obs.comparisons===obs.checks.length,"actual closed observation checks");
  exact(obs.plan,B.plan,"actual observation exact reviewed plan");
  exact(obs.documents,refs,"all six actual observation document pins");
  exact([obs.run_id,obs.job_id,obs.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"actual observation origin");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"pure actual observer");
  const inv=native.inventory,custody=native.custody;
  exact(refs.custody,B.actual_evidence.custody,"exact actual Root custody pin");
  exact([native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"],"terminal original run");
  require(Array.isArray(native.jobs.jobs)&&native.jobs.jobs.length===1,"sole native job");
  exact([native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"],"terminal original job");
  exact(native.activation,plan.original_activation,"whole original activation");
  exact(refs.activation,plan.frozen.activation,"original activation pin");
  exact([custody.schema,custody.status,custody.run_id,custody.job_id,custody.head],["P196_FINITE196_NATIVE31_ROOT_CUSTODY_V1","ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE",B.origin.run_id,B.origin.job_id,B.origin.head],"Root current custody");
  for(const name of ["run","jobs","result","inventory","activation"])exact(custody.documents[name],refs[name],"Root authenticated "+name);
  require(custody.complete_current_member_access===true&&pinOK(custody.original_job_log),"complete Root byte custody");
  exact(native.result.inventory,refs.inventory,"result inventory pointer");
  exact([native.result.run_id,native.result.head],[B.origin.run_id,B.origin.head],"result origin");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE31_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"original inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"full current inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"observer read every current member");
  exact([rb.schema,rb.status,rb.inventory],["P196_NATIVE31_ROOT_WHOLE_MEMBER_READBACK_V1","ALL_ORIGINAL_MEMBER_BYTES_MATCH",refs.inventory],"exact complete current-byte readback");
  require(Array.isArray(rawReadback.checks)&&rawReadback.checks.length===inv.files.length,"complete readback cardinality");
  exact([rawReadback.members,rawReadback.unique_members,rawReadback.comparisons,rawReadback.total_bytes],[inv.file_count,inv.unique_blob_count,inv.file_count,inv.total_bytes],"literal actual readback totals");
  exact(rawReadback.findings,[],"whole-member readback no findings");
  exact(custody.whole_member_readback,D.member_readback.pin,"Root authenticated exact readback document");
  exact(custody.documents.inventory,rb.inventory,"readback exact original inventory custody");
  exact(observerReceipt.peer,B.observer_peer,"exact Root observer source peer in authenticated actual receipt");
  exact([rawReadback.checkpoint,custody.physical_checkpoint],[B.actual_physical_checkpoint,B.actual_physical_checkpoint],"complete actual physical checkpoint objects");
  exact([rawReadback.checkpoint.commit,custody.physical_checkpoint.commit,inv.raw_tree],[B.actual_evidence.physical_commit,B.actual_evidence.physical_commit,B.actual_evidence.raw_tree],"readback physical original bytes");
  exact(custody.physical_path_readback,B.actual_evidence.physical_stage_readback,"Root exact physical path-readback authority");
  require(/^[0-9a-f]{40}$/.test(rb.physical_checkpoint),"physical current-byte commit");
  exact([physicalReadback.schema,physicalReadback.status,physicalReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"whole physical placement verification");
  exact([physicalReadback.commit,physicalReadback.tree,physicalReadback.parent,physicalReadback.paths],[B.actual_physical_checkpoint.commit,B.actual_physical_checkpoint.tree,B.actual_physical_checkpoint.parent,B.actual_physical_checkpoint.paths],"exact bound physical checkpoint readback origin");
  exact(physicalReadback.commit,rb.physical_checkpoint,"physical readback commit matches whole member custody");
  require(Array.isArray(physicalReadback.checks)&&physicalReadback.checks.length===physicalReadback.paths,"complete physical placement cardinality");
  const physicalPaths=new Map();
  for(const row of physicalReadback.checks){require(typeof row.path==="string"&&!physicalPaths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched physical placement");physicalPaths.set(row.path,row.sha);}
  const rawPrefix=plan.checkpoint_root+"/original/";
  exact(rawPrefix,B.actual_member_prefix,"exact Root physical original-member prefix");
  const originalCompanions={"ORIGINAL_RUN.json":refs.run,"ORIGINAL_JOBS.json":refs.jobs,"ORIGINAL_JOB_LOG.txt":custody.original_job_log,"ORIGINAL_JOB_LOG_RECEIPT.json":custody.original_job_log_receipt,"ORIGINAL_RESULT.json":refs.result,"ORIGINAL_INVENTORY.json":refs.inventory,"ROOT_ACTIVATION_RECEIPT.json":D.current_publication_receipt.pin};
  for(const [name,pin] of Object.entries(originalCompanions)){require(!inv.files.some(r=>r.path===name),"external original metadata distinct from inventory "+name);exact(physicalPaths.get(rawPrefix+name),pin.git_blob,"exact physical original metadata "+name);}
  exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).sort(),[...inv.files.map(r=>rawPrefix+r.path),...Object.keys(originalCompanions).map(name=>rawPrefix+name)].sort(),"exact original-prefix inventory plus seven authenticated metadata files");
  for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"physical original placement "+row.path);
  const binaryMembers=rb.members.filter(row=>row.path.endsWith(".olean"));
  require(rb.members.every(row=>["utf8","base64"].includes(row.encoding)),"exact complete member encoding scopes");
  exact(rb.members.filter(row=>row.encoding==="base64").map(row=>row.path).sort(),binaryMembers.map(row=>row.path).sort(),"every binary object whole-read in base64 scope");
  const rowOrigin={run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head,stage:B.origin.stage};
  for(const row of rb.members){exact(row.origin,rowOrigin,"every original whole-read origin "+row.path);exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"whole-read member exact physical placement "+row.path);}
  exact([custody.result_record.pin,custody.result_record.result],[refs.result,native.result],"complete exact Root result-record custody");
  const logReceipt=read(D.original_log_receipt,"sole original log acquisition receipt",B.actual_evidence.original_log_receipt);
  exact(custody.original_job_log_receipt,D.original_log_receipt.pin,"authenticated original log receipt");
  exact([logReceipt.schema,logReceipt.status],["P196_NATIVE31_ORIGINAL_LOG_RECEIPT_V1","ORIGINAL_RESPONSE_SAVED"],"original log receipt exact schema");
  exact([logReceipt.run_id,logReceipt.job_id,logReceipt.head,logReceipt.stage,logReceipt.attempt],[B.origin.run_id,B.origin.job_id,B.origin.head,B.origin.stage,1],"sole original log exact origin");
  exact([logReceipt.requests,logReceipt.raw],[B.observer_execution.original_job_log_requests,custody.original_job_log],"sole original log request and whole saved response");
  require(pinOK(logReceipt.request),"immutable original request record");
  exact(observerReceipt.schema,"P196_NATIVE31_ROOT_OBSERVER_RECEIPT_V1","actual original observer receipt schema");
  exact([observerReceipt.source,observerReceipt.plan,observerReceipt.peer,observerReceipt.input,observerReceipt.output,observerReceipt.member_readback],[B.observer,B.plan,B.observer_peer,D.observer_input.pin,D.observation.pin,D.member_readback.pin],"exact complete actual observer receipt custody");
  exact([observerReceipt.actual_invocations,observerReceipt.completed_results,observerReceipt.original_job_log_requests,logReceipt.requests],[B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.original_job_log_requests,1],"actual observer execution and sole original log exact receipt fields");
  exact([observerReceipt.comparisons,observerReceipt.findings],[obs.comparisons,[]],"actual observer complete review result");
  exact(observerReceipt.source_dispositions,obs.source_dispositions,"whole actual source partition retained in receipt");
  exact([observerReceipt.admitted_source_count,observerReceipt.admitted_full_types,observerReceipt.admitted_ordered_audits],[obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],"actual receipt source/type/audit counts");
  const observerEntry=read(D.observer_entry,"Root original observer entry record",B.actual_evidence.observer_entry);
  exact(observerReceipt.entry,D.observer_entry.pin,"exact original observer entry pin");
  exact([observerEntry.schema,observerEntry.source,observerEntry.plan,observerEntry.peer,observerEntry.input,observerEntry.member_readback],["P196_NATIVE31_ROOT_OBSERVER_ENTRY_V1",B.observer,B.plan,B.observer_peer,D.observer_input.pin,D.member_readback.pin],"original observer entry exact whole input identities");
  exact([observerEntry.actual_invocations,observerEntry.automatic_retry],[1,false],"one original observer entry without automatic retry");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"exact reviewed pure-observer result records no execution or endpoint replay");
  exact(plan.current_publication_history,B.current_native31_publication_history,"complete current publication history retained");
  const publicationReceipt=read(D.current_publication_receipt,"current original activation receipt",B.current_native31_publication_history.activation_receipt);
  exact(publicationReceipt.schema,"P196_NATIVE31_ROOT_PUBLISHER_RECEIPT_V1","current publisher receipt exact schema");
  exact([publicationReceipt.invocation,publicationReceipt.activation_successful,publicationReceipt.automatic_retry],[1,true,false],"one successful publication without automatic retry");
  exact(publicationReceipt.source,B.control_publisher,"exact reviewed original publisher");
  const publicationSuccess=publicationReceipt.result;
  exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.ref.success,publicationSuccess.checks],[B.origin.stage,B.origin.head,refs.activation,true,6],"sole actual original activation with all six current-parent checks");
  exact([native.activation.controller,native.activation.manifest,native.activation.workflow,native.activation.peer,native.activation.release],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"actual original activation controls and release retained literally");
  exact([native.activation.source_count,native.activation.full_public_type_count,native.activation.ordered_audit_count,native.activation.prior_provider_compiler_invocations_authorized],[B.expected_counts.new_sources,B.expected_counts.public_types,B.expected_counts.ordered_audits,0],"actual activation exact frozen source/type counts and no provider replay");
  exact([B.current_native31_publication_history.publisher_invocations,B.current_native31_publication_history.actual_native_activations],[1,1],"current publisher1 native1 history");
  exact([B.current_native31_publication_history.actual_activation_parent,B.current_native31_publication_history.actual_activation_head],[B.origin.stage,B.origin.head],"actual parent and head separate from initial checkpoint");
  exact(publicationReceipt.checkpoint.commit,B.current_native31_publication_history.initial_stage_checkpoint,"initial physical stage separate from actual parent");
  exact(publicationReceipt.checkpoint_readback,B.current_native31_publication_history.initial_stage_readback,"initial stage complete path readback");
  exact(B.current_native31_publication_history.publication_result,{record:D.current_publication_receipt.pin,path:["result"]},"immutable embedded publication result selector");
  const expectedControlRows=["controller","manifest","workflow","peer","release"].map(name=>({name,path:name==="workflow"?plan.workflow_path:plan.checkpoint_root+"/"+({controller:"CONTROLLER.py",manifest:"MANIFEST.json",peer:"PEER.json",release:"ROOT_RELEASE.json"}[name]),pin:plan.frozen[name==="peer"?"control_peer":name]}));
  const preflightBasis=B.current_native31_publication_history.parent_preflight_basis;
  exact(preflightBasis.required_files,expectedControlRows,"five exact immutable actual-parent control requirements");
  exact([preflightBasis.publisher,preflightBasis.returned_result,preflightBasis.successful_checks,preflightBasis.activation_absent_required],[B.control_publisher,{record:D.current_publication_receipt.pin,path:["result"]},6,true],"complete current-parent preflight basis");
  const publisherSource=D.current_publisher_source;
  require(publisherSource&&typeof publisherSource.raw==="string"&&pinOK(publisherSource.pin),"complete exact reviewed publisher source");
  exact(textPin(publisherSource.raw),publisherSource.pin,"whole publisher source bytes");exact(publisherSource.pin,B.control_publisher,"reviewed publisher identity");
  for(const token of ['const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});','checks:checks.length','return{activation_absent:true};','throw Error("native31 actual-parent mismatch "+name)','force:false'])require(publisherSource.raw.includes(token),"literal reviewed publisher guard "+token);
  const initialStageReadback=read(D.current_initial_stage_readback,"initial physical control-stage readback",B.current_native31_publication_history.initial_stage_readback);
  exact([initialStageReadback.schema,initialStageReadback.status,initialStageReadback.commit,initialStageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.current_native31_publication_history.initial_stage_checkpoint,0],"exact initial physical stage custody");
  require(initialStageReadback.checks.length===initialStageReadback.paths&&initialStageReadback.checks.every(r=>r.matched===true),"complete initial stage path matches");
  for(const row of expectedControlRows)require(initialStageReadback.checks.some(x=>x.path===row.path&&x.sha===row.pin.git_blob&&x.matched===true),"initial physical exact canonical control "+row.name);
  exact([native.result.old_original_endpoint_requests,native.result.git_ref_changes],[0,0],"actual original result records no prior endpoint or ref action");
  exact(native.activation.prior_provider_compiler_invocations_authorized,0,"actual activation authorizes no prior provider recompilation");


  const members=new Map(),seenReadback=new Set();
  for(const row of inv.files){require(typeof row.path==="string"&&!members.has(row.path)&&pinOK(row.pin),"unique exact original member");members.set(row.path,row.pin);}
  for(const row of rb.members){require(members.has(row.path)&&!seenReadback.has(row.path),"one readback per original member");seenReadback.add(row.path);exact(row.pin,members.get(row.path),"readback expected "+row.path);exact(row.matched,true,"Root complete actual-byte match "+row.path);}
  exact(new Set(inv.files.map(r=>r.pin.git_blob)).size,inv.unique_blob_count,"exact unique current blobs");
  exact(inv.files.reduce((n,r)=>n+r.pin.bytes,0),inv.total_bytes,"exact current raw bytes");
  const member=path=>{require(members.has(path),"missing current member "+path);return members.get(path);};
  const targets=plan.targets,states=obs.source_dispositions;
  require(Array.isArray(targets)&&targets.length===B.expected_counts.new_sources&&Array.isArray(states)&&states.length===targets.length,"complete selected identities");
  exact(obs.selected_sources,targets.length,"selected source count");
  exact(obs.complete_batch,obs.status==="VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","no inferred batch completion");
  if(obs.complete_batch)require(members.has("BATCH_RECEIPT.json"),"actual complete batch member");
  else require(!members.has("BATCH_RECEIPT.json")&&members.has("CONTROLLER_FAILURE.json"),"actual incomplete output");
  const allowed=new Set(["EXPLICIT_UNINVOKED","NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE","UNKNOWN_AFTER_SOURCE_PROCESS_ENTRY","UNKNOWN_AFTER_SOURCE_CONSUMPTION","SOURCE_REJECTED","SOURCE_TIMEOUT","SOURCE_PASS_TYPE_INCOMPLETE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_QUALIFICATION_INCOMPLETE","SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT"]);
  const consumed=[],uninvoked=[],rejected=[],unresolved=[],notEntered=[],passStates=[];
  const oldIDs=new Set(ledger.excluded_source_ids),oldModules=new Set(prior.providers.map(r=>r.module));
  for(let i=0;i<targets.length;i++){
    const t=targets[i],s=states[i],folder="source_"+i;
    exact([t.index,s.index,s.module,s.source],[i,i,t.module,t.source],"exact source disposition "+i);
    require(!oldIDs.has(t.source.git_blob)&&!oldModules.has(t.module),"fresh selected identity "+i);
    require(allowed.has(s.status)&&typeof s.consumed==="boolean","explicit disposition "+i);
    exact(s.consumed,members.has(folder+"/SOURCE_CONSUMED.json"),"actual consumption marker "+i);
    if(s.consumed)consumed.push(copy(s));
    if(s.status==="EXPLICIT_UNINVOKED"){require(!s.consumed&&members.has(folder+"/UNINVOKED.json"),"explicit uninvoked evidence "+i);uninvoked.push(copy(s));}
    else if(s.status==="NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE"){require(!s.consumed&&!obs.complete_batch,"preentry absence "+i);notEntered.push(copy(s));}
    else{
      require(s.consumed,"nonempty disposition consumed "+i);
      if(s.status==="SOURCE_AND_TYPE_PASS_CANDIDATE")passStates.push(s);
      else if(["SOURCE_REJECTED","SOURCE_TIMEOUT","SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT"].includes(s.status))rejected.push(copy(s));
      else unresolved.push(copy(s));
    }
  }
  if(obs.complete_batch)require(unresolved.length===0&&notEntered.length===0,"complete partition cannot hide unresolved identities");
  if(obs.status==="VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY")require(consumed.length===0,"actual zero-entry status");
  if(consumed.length)exact(obs.restored_providers,185,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===185,"preentry restore scope");
  const candidates=obs.admitted_candidates;
  require(Array.isArray(candidates),"actual admission candidates");
  exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted");
  const admissions=[];
  for(const c of candidates){
    const t=targets[c.index],folder="source_"+c.index,tf=folder+"_public_types";
    exact([c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits],"complete current candidate identity "+c.index);
    exact(member(folder+"/SOURCE.lean.txt"),t.source,"actual literal source "+c.index);
    exact(member(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"actual literal driver "+c.index);
    require(pinOK(c.object)&&c.object.bytes>0,"positive actual object "+c.index);
    exact(c.object_member,{path:folder+"/"+t.module.split(".").at(-1)+".olean",pin:c.object},"exact source object member "+c.index);
    exact(member(c.object_member.path),c.object,"current original source object "+c.index);
    exact(c.type_object_member.path,tf+"/Audit.olean","exact type object path "+c.index);
    exact(member(c.type_object_member.path),c.type_object_member.pin,"current original type object "+c.index);
    require(c.type_object_member.pin.bytes>0,"positive original type object "+c.index);
    exact([c.source_receipt,c.qualified_receipt,c.type_receipt],[member(folder+"/RECEIPT.json"),member(folder+"/QUALIFIED_RECEIPT.json"),member(tf+"/RECEIPT.json")],"exact actual receipts "+c.index);
    require(Array.isArray(c.printed_axioms),"complete printed axioms "+c.index);
    exact(c.printed_axioms.map(r=>r.declaration),t.audits,"literal ordered actual audits "+c.index);
    require(c.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"standard original axioms only "+c.index);
    const evidence={
      consumed:member(folder+"/SOURCE_CONSUMED.json"),started:member(folder+"/PROCESS_STARTED.json"),
      source_receipt:c.source_receipt,qualified_receipt:c.qualified_receipt,
      source_stdout:member(folder+"/STDOUT.txt"),source_stderr:member(folder+"/STDERR.txt"),
      type_entry:member(tf+"/AUDIT_ENTRY.json"),type_receipt:c.type_receipt,
      type_stdout:member(tf+"/STDOUT.txt"),type_stderr:member(tf+"/STDERR.txt")
    };
    admissions.push({index:c.index,module:t.module,source:copy(t.source),object:copy(c.object),status:"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",original_run:copy(B.origin),public_types:t.public_type_audit.public_type_count,ordered_source_audits:copy(t.audits),ordered_type_audits:copy(t.public_type_audit.audits),printed_axioms:copy(c.printed_axioms),driver:copy(t.public_type_audit.source),evidence,object_member:copy(c.object_member),type_object_member:copy(c.type_object_member),scope:"Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.",source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)});
  }
  exact([obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],[admissions.length,admissions.reduce((n,r)=>n+r.public_types,0),admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],"real admission totals");
  const totalProviders=185+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1114+consumed.length,"only actually consumed fresh identities added");
  for(const s of [...uninvoked,...notEntered])require(!ids.includes(s.source.git_blob),"untouched identities remain eligible");
  const selectedEvidence=targets.map(t=>{
    const folder="source_"+t.index,tf=folder+"_public_types",s=states[t.index];
    const files=inv.files.filter(r=>r.path.startsWith(folder+"/")||r.path.startsWith(tf+"/")).map(copy);
    const objectPath=folder+"/"+t.module.split(".").at(-1)+".olean";
    return{index:t.index,module:t.module,source:copy(t.source),driver:copy(t.public_type_audit.source),
      source_API:copy(t.api),source_peer:copy(t.peer),imports:copy(t.imports),original_run:copy(B.origin),
      required_public_types:t.public_type_audit.public_type_count,
      ordered_source_audits:copy(t.audits),ordered_type_audits:copy(t.public_type_audit.audits),
      disposition:copy(s),original_members:files,
      original_object:members.has(objectPath)?{path:objectPath,pin:member(objectPath),admitted:s.status==="SOURCE_AND_TYPE_PASS_CANDIDATE"}:null};
  });
  const origin=copy(B.origin);
  const adoption={
    schema:"P196_FINITE196_NATIVE31_ROOT_ADOPTION_V1",
    status:obs.complete_batch?"VERIFIED_COMPLETE_NATIVE31_PARTITION":obs.status==="VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"?"VERIFIED_NATIVE31_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY":"VERIFIED_INCOMPLETE_NATIVE31_OUTPUT_WITH_EXACT_CONSUMPTION",
    origin,inventory:refs.inventory,custody:refs.custody,observer:B.observer,observer_plan:B.plan,
    observer_input:D.observer_input.pin,observer_result:D.observation.pin,observer_peer:B.observer_peer,
    actual_observer_invocations:B.observer_execution.actual_observer_invocations,
    complete_results:B.observer_execution.complete_results,original_job_log_requests:B.observer_execution.original_job_log_requests,
    observer_execution:copy(B.observer_execution),
    current_native31_publication_history:copy(B.current_native31_publication_history),
    actual_observer_receipt:D.observer_receipt.pin,
    prior_native30_observer_execution:copy(B.prior_native30_observer_execution),
    prior_native30_ratification:B.prior_native30_ratification,
    prior_native30_data_adopter_history:copy(B.prior_native30_data_adopter_history),
    prior_native30_publication_history:copy(B.prior_native30_publication_history),
    prior_native29_observer_execution:copy(B.prior_native29_observer_execution),
    prior_native29_ratification:B.prior_native29_ratification,
    prior_native29_data_adopter_history:copy(B.prior_native29_data_adopter_history),
    prior_native29_publication_history:copy(B.prior_native29_publication_history),
    prior_native28_observer_execution:copy(B.prior_native28_observer_execution),
    prior_native28_ratification:B.prior_native28_ratification,
    prior_native28_data_adopter_history:copy(B.prior_native28_data_adopter_history),
    prior_native28_publication_history:copy(B.prior_native28_publication_history),
    prior_native27_observer_execution:copy(B.prior_native27_observer_execution),
    prior_native27_ratification:B.prior_native27_ratification,
    prior_native27_data_adopter_history:copy(B.prior_native27_data_adopter_history),
    prior_native27_publication_history:copy(B.prior_native27_publication_history),
    prior_native26_observer_execution:copy(B.prior_native26_observer_execution),
    prior_native26_ratification:B.prior_native26_ratification,
    prior_native26_data_adopter_history:copy(B.prior_native26_data_adopter_history),
    prior_native26_publication_history:copy(B.prior_native26_publication_history),
    prior_native24_observer_execution:copy(B.prior_native24_observer_execution),
    prior_native24_ratification:B.prior_native24_ratification,
    prior_native24_data_adopter_history:copy(B.prior_native24_data_adopter_history),
    prior_native24_publication_history:copy(B.prior_native24_publication_history),
    prior_native25_zero_entry_history:copy(B.prior_native25_zero_entry_history),
    prior_native23_observer_execution:copy(B.prior_native23_observer_execution),
    prior_native23_ratification:B.prior_native23_ratification,
    prior_native23_publication_history:copy(B.prior_native23_publication_history),
    prior_native22_observer_execution:copy(B.prior_native22_observer_execution),
    prior_native22_ratification:B.prior_native22_ratification,
    prior_native21_observer_execution:copy(B.prior_native21_observer_execution),
    prior_native21_ratification:B.prior_native21_ratification,
    prior_native20_observer_execution:copy(B.prior_native20_observer_execution),
    prior_native20_ratification:B.prior_native20_ratification,
    prior_native19_observer_execution:copy(B.prior_native19_observer_execution),
    prior_native19_ratification:B.prior_native19_ratification,
    prior_native18_observer_execution:copy(B.prior_native18_observer_execution),
    prior_native18_ratification:B.prior_native18_ratification,
    prior_native17_observer_execution:copy(B.prior_native17_observer_execution),
    prior_native17_ratification:B.prior_native17_ratification,
    prior_native16_observer_execution:copy(B.prior_native16_observer_execution),
    prior_native16_observer_error_history:D.prior_observer_error_history.pin,
    prior_native16_ratification:B.prior_native16_observer_history.ratification,
    comparisons:obs.comparisons,findings:[],complete_batch:obs.complete_batch,
    source_and_type_admissions:admissions,rejected_sources:rejected,consumed,uninvoked,
    unresolved_sources:unresolved,no_source_entry:notEntered,source_dispositions:copy(states),
    selected_source_evidence:selectedEvidence,
    original_provider_count:185,provider_count_after_admission:totalProviders,
    prior_actual185:B.prior_providers,prior_adoption:B.prior_adoption,
    prior_native12_adoption:B.prior_native12_adoption,
    prior_held_base_safety_adoption:B.prior_held_base_safety_adoption,
    prior_provider_scopes_unchanged:true,new_original_object_bytes:newBytes,provider_recompilations:0,
    physical_checkpoint:{commit:rb.physical_checkpoint,raw_tree:inv.raw_tree},
    physical_readback:D.member_readback.pin,binary_full_readback:D.member_readback.pin,
    qualification:"Only original source+full-type PASS candidates are admitted. Rejected, unresolved, explicit-uninvoked and zero-entry records remain distinct. No result or partition completion is inferred.",
    historical_native11_pre_entry:copy(B.historical_native11_pre_entry),
    global_status:copy(priorAdoption.global_status),
    closed_original_routes:copy(priorAdoption.closed_original_routes),
    additional_prior_closed_routes:copy(priorAdoption.additional_prior_closed_routes),
    native31_route_owner:"Root alone owns route closure; this data-only helper performs no original endpoint, observer, native or ref action."
  };
  const adoptionDoc=wrap(adoption);
  const current={
    schema:"P196_CURRENT_ORIGINAL"+ids.length+"_CONSUMPTION_V1",
    status:"ROOT_ADOPTED_CURRENT_EXACT"+ids.length,
    prior_context:B.prior_consumption,prior_count:1114,native31_adoption:adoptionDoc.pin,
    native31_observation:D.observation.pin,native31_inventory:refs.inventory,
    entered_native31:consumed,entered_native31_count:consumed.length,native31_uninvoked:uninvoked,
    native31_unresolved:unresolved,native31_no_source_entry:notEntered,
    excluded_source_ids:ids,count:ids.length,
    ordering:"SORTED_UNION_PRIOR1114_AND_EXACT_NATIVE31_SOURCE_CONSUMED_MARKERS",
    source_or_provider_or_audit_execution_by_author:0,historical_registry_or_ledger_writes:0,original_endpoint_requests:0
  };
  const currentDoc=wrap(current),providers=[...prior.providers,...admissions];
  exact(providers.slice(0,185),prior.providers,"first185 complete rows remain literal");
  require(new Set(providers.map(r=>r.module)).size===providers.length,"no qualified module replacement");
  const pool={
    schema:"P196_ACTUAL"+totalProviders+"_QUALIFIED_PROVIDER_TABLE_V1",
    status:obs.complete_batch?"ACTUAL_COMPLETE_FINITE196_NATIVE31_PARTITION_ADOPTED":"ACTUAL_VERIFIED_PARTIAL_FINITE196_NATIVE31_EVIDENCE_ADOPTED",
    retained_actual185:B.prior_providers,adoption:adoptionDoc.pin,
    ["current"+ids.length]:currentDoc.pin,
    providers,counts:{prior_qualified:185,new_source_and_type_admissions:admissions.length,providers:totalProviders,total_object_bytes:98338896+newBytes,new_object_bytes:newBytes,new_public_types:admissions.reduce((n,r)=>n+r.public_types,0),new_ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)},
    binary_full_readback:{prior185:copy(prior.binary_full_readback),native31:D.member_readback.pin},
    qualification:"First185 provider rows are literal. Only exact actual Native31 source+full-type admissions are appended. Rejected, unresolved and uninvoked sources are not providers; no old proof/type credit is enlarged."
  };
  exact(pool.providers.reduce((n,r)=>n+r.object.bytes,0),pool.counts.total_object_bytes,"derived total object bytes");
  const poolDoc=wrap(pool);
  return{schema:"P196_FINITE196_NATIVE31_ADOPTION_BUILDER_RESULT_V1",status:"DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc},counts:{prior_providers:185,admitted:admissions.length,providers:totalProviders,entered:consumed.length,rejected:rejected.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,exclusions:ids.length,new_public_types:pool.counts.new_public_types,new_ordered_audits:pool.counts.new_ordered_audits},complete_batch:obs.complete_batch,execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},root_action_required:"Root alone reviews, publishes and adopts these derived immutable documents."};
}
