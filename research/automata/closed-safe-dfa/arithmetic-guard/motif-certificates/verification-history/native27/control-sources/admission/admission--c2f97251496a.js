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

const NATIVE27_ADOPTION_BINDINGS={"schema":"P196_FINITE196_NATIVE27_ADOPTION_BINDINGS_V1","plan":{"git_blob":"bec4445fc6a46a2d87104bfbec331c1c16cb1897","bytes":288278,"sha256":"faa4af688901f2ba0779a4baba540e8d512ea886403cbd666e8af464bf2bca13"},"observer":{"git_blob":"dcc32b602695eb2597e2f12b9bb8c86930e10d41","bytes":29366,"sha256":"a6fbc06fb67167c47aac0f0876b840fe9d35ef41b2c0363909ef092004b07407"},"observer_schema":{"git_blob":"04b2154b3397ca38c9a3c9375edbca83b3ca5af1","bytes":8925,"sha256":"cf51b12b7fc616526d998c4a20dd1ffc4c3c19592d2939e9c68960f548e58e34"},"observer_peer":{"git_blob":"588b72b22349680025b0f2060fef0497b2b9a108","bytes":5202,"sha256":"c70e9dbe62d0248ad9cb0ec0c269fd6f3f1185efc482417a9629fceb24945e41"},"prior_providers":{"git_blob":"a7306e0502b3cd13fe5719944779cdcd708846a1","bytes":771140,"sha256":"be2651ea92bdd0890ab2b3cff64166179e98e8595020f6770a53f23cb7aebe32"},"prior_consumption":{"git_blob":"d66a461ec4839809fa3298a71b750ced5599a40c","bytes":55388,"sha256":"66b265d98d6e908b80850d4049d1b02a5861bc23a888d21c34d5518a72c7a453"},"prior_adoption":{"git_blob":"6e0d52122235e2740dc67e5e5da6d041aea0c832","bytes":74256,"sha256":"acd42a2e486693f349d3247e12a0c726d92bc6f3022265ed0c5919d22a37c2cd"},"origin":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1},"expected_counts":{"copied_providers":168,"copied_object_bytes":86736088,"new_sources":5,"source_bytes":112312,"drivers":5,"driver_bytes":10129,"public_types":10,"ordered_audits":10},"parent_schemas":{"providers":"P196_ACTUAL168_QUALIFIED_PROVIDER_TABLE_V1","current":"P196_CURRENT_ORIGINAL1089_CONSUMPTION_V1","adoption":"P196_FINITE196_NATIVE26_ROOT_ADOPTION_V1"},"historical_native11_pre_entry":{"closure":{"git_blob":"b2c7ec06304b93204cb5f67e1b79aa5426443d37","bytes":6495,"sha256":"d8eb74a4a965ac99fd75702745bde8023c0c2954952e3259fe91739a29514805"},"status":"CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY","source_entries":0,"type_entries":0,"admissions":0,"consumption_delta":0,"actual_observer_invocations":0,"retained_authority":{"adoption":{"git_blob":"737545e4e9212e2675baa2e8200ed6d2d9ca96b9","bytes":51744,"sha256":"da02b2ba7f2a373e984dd22d21168e2f24ab9bb8e95fc3854f82b37b7aac869a"},"actual127":{"git_blob":"4f02b3f52166e8990e2f20c9f2b2892ade9b0f28","bytes":524384,"sha256":"c43a7e877c601875faf7708c5a6f4b4615ec16ea6aa0c7398654c8672b5746da"},"current1033":{"git_blob":"708a03f97f0c1bbef749111990714e67cd05c71a","bytes":52313,"sha256":"20874ead933eef365025266a2bae914444ad63896c9b21e06838a8218d721665"}},"all_selected_sources_remain_unentered":true},"prior_native12_adoption":{"git_blob":"2e001c14b733a1586bbc3c59a88cf0d230514521","bytes":36316,"sha256":"9cd2bef2690fa0ac4edb1e3d8e043e2e61645ca2b15592bb1b0899d1b3104031"},"prior_held_base_safety_adoption":{"git_blob":"18824a3472d6f46ea179a80c35663500ea47acee","bytes":22204,"sha256":"1adbadc1c7a391d15690dae59f4f89e034fe54380f16716f7602b1f70e70040c"},"actual_evidence":{"observation":{"git_blob":"a77df88fb1b0ce7a0b2c65e5649ecfca7a531859","bytes":82110,"sha256":"414eabcc9aefe9f66fefe2c6e6254b505e6c3efeb2e07c34d5fe5db7eb572377"},"observer_input":{"git_blob":"8984a12af675b42ea4fc38d4a7a31087f4758efc","bytes":40403,"sha256":"d6579847c7776a0a004c67e4e8499a29b9d2cac4120e8f71ffec0bbb5fdacb64"},"member_readback":{"git_blob":"98a83bb8452e031c4c39685765c6bafb520d5280","bytes":18829,"sha256":"e8342feffdd22709ee41b99d99e80f72ebcccb6e62abe90c5096f8e4834eee74"},"custody":{"git_blob":"aa644f1abb69cd6e7ff68ec4a2fddb66475e3421","bytes":3949,"sha256":"e5dbe6d86f16340fbfbb4f7acb14e24251acb4b04b0addd71d94226c343b1d41"},"physical_stage_readback":{"git_blob":"dc78a2cc308ded6a5a2aff9e3547cda15cca713d","bytes":13220,"sha256":"4f0291223a9c78cf5f296ebd7842a4d83f9f95cc1b67fe4ba262cba8d5acf09f"},"physical_commit":"a3a0fc18f4db5b9a738ccd0bc8db14bd2b409234","raw_tree":"c68b17121b93827ae04e17582e28375cd7077efb","observer_receipt":{"git_blob":"073b07cae9a3c18d57244b8ee089f21d3a1adb3f","bytes":2037,"sha256":"f8bf9f0ab908ccaeb6217a0d81098888156af0fcb94ba2765ffc4803f72b4614"}},"observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native16_observer_execution":{"actual_observer_invocations":2,"complete_results":1,"original_job_log_requests":1,"first_invocation_status":"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE","first_invocation_completion":"NOT_ASSERTED","invalid_serialization":{"git_blob":"0967ef424bce6791893e9a57bb952f80fd536e93","bytes":3,"sha256":"ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"}},"prior_native16_observer_history":{"observer":{"git_blob":"ff0d8877452e0e2e1b3f5e60d5b1105b4d207a24","bytes":29366,"sha256":"01b382470205df761af52ba423549117c15d60f01e8a7d8cc2d7d8bc6587b8f9"},"plan":{"git_blob":"0c2253aa9c204ec2b66b2882ec1419aa23f36c3b","bytes":199180,"sha256":"66935364388ba11ee46d2942162ce33687d41fb042a49d98dd16ed6160edf7a6"},"input":{"git_blob":"e5cc0fc760b0433c7d93097352f3cbaea6dcb622","bytes":41191,"sha256":"8f74217b4d397cd68da02f0afec94beacca6eaec7cc7ad83782d277e67436785"},"valid_observation":{"git_blob":"c3385d0d457f3556ba036fcec99f566839d50c08","bytes":89029,"sha256":"40cd48ea1b06a4635a27cd81f2b4a19f8da5f08c87ee5a46ec84cae182f4d8ea"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"},"ratification":{"git_blob":"4d837c8e839728dc9bf1c096d27c7f9984caad6c","bytes":3897,"sha256":"4447609be3ab827a1421101e92e682ccd413fdbaa3f1aefd568ad2a015b7fc44"}},"prior_native17_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native17_ratification":{"git_blob":"b257cd6900e2b524fa525d7d11575f766068309f","bytes":3724,"sha256":"42bfb8ee5a499ef565c48d0037e4489fc86da037ae4983d6ec2f1504e0356f7e"},"prior_native18_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native18_ratification":{"git_blob":"4c893c6a850becf69f18b2ca03cc345866f2bcb0","bytes":4057,"sha256":"c93e30e06af69a501754e8c62d5ba3bbaef98df5c4f9faaf201b2fc541cff10f"},"prior_native19_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native19_ratification":{"git_blob":"5d7cae83d7adfbabef03ec04eed0755036ad6c1c","bytes":3985,"sha256":"d2d75033eeab0036323ac3b6a033f58d52378e2e4f28850c9bba2148ccfba91d"},"prior_native20_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native20_ratification":{"git_blob":"657d6c000f8f4923c84dda6c8cdc3bd4a2955bf7","bytes":4696,"sha256":"9270d0b9f4683c1a017b8c5ff379b4629221f1b8f599a5c8ebe2d5871e24d323"},"prior_native21_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native21_ratification":{"git_blob":"b2fe4f45c4086850145ffdfe8e282f10ec8ec039","bytes":6056,"sha256":"b34726bd01aee22d88dddff1943561a8595c75c09826ba50eff302cc196a43e0"},"prior_native22_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native22_ratification":{"git_blob":"ce506f15df7d2e8ca019f88652f61231b589356e","bytes":5402,"sha256":"2c417177fd5a4e5a75a415da357f187af41aa6cdbeebb312059f6c797dd74c7b"},"prior_native23_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native23_ratification":{"git_blob":"3ae00d0e092328b95a13249ba4ff5b257f083779","bytes":6008,"sha256":"8d79fee9fa9a38b0264c5e6d5d5d81245847093be62103e74bad2bd074a87e40"},"prior_native23_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"activation_receipt":{"git_blob":"4032717e17b1db7d9d83ff2beb39b6894cb14d0e","bytes":3863,"sha256":"cee75369c025fa003844a29e5c26367668fe5da35c5f30656d45f63f6e16e2f8"},"lost_CAS_no_entry":{"git_blob":"7f8c92af2f650c1c391c8acf081c232ad6500737","bytes":1001,"sha256":"7d179abe8249939286003b57970e9ed74f7121e8e70050ef470ce14fee585856"}},"prior_native24_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native24_ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"},"prior_native24_data_adopter_history":{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}},"prior_native25_zero_entry_history":{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false},"prior_native24_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}},"prior_native26_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native26_ratification":{"git_blob":"5a8cae0bb3626bc63570f8623c7d649739bd6e56","bytes":14858,"sha256":"36b4e4e212fc50593863489755dfa17a49e5f1d858046dc62e1ab2ebb62e0513"},"prior_native26_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"3c35917a3f611dc2dfa61d035e6073efec3c7e78","bytes":1860,"sha256":"5fa47fc8f16121ee7c0c74436b94e6acd4f8aa124847677703b80cc101dd2c61"}},"prior_native26_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"306eec71390a486e5002ca44df56e8d3b5ca5775","bytes":4056,"sha256":"b239f8b6f92c160156b3733f536737791542f0a03628c75a1cb95668ae4bcff8"}},"historical_native24_adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"}};
function buildFinite196Native27Adoption(input){
  const B=NATIVE27_ADOPTION_BINDINGS;
  const require=(ok,label)=>{if(!ok)throw Error("Native27 adoption input: "+label);};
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
  require(input&&input.schema==="P196_FINITE196_NATIVE27_ADOPTION_BUILDER_INPUT_V1","exact input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete documents");
  const plan=read(D.plan,"plan",B.plan);
  const prior=read(D.prior_providers,"prior168",B.prior_providers);
  const ledger=read(D.prior_consumption,"prior1089",B.prior_consumption);
  const priorAdoption=read(D.prior_adoption,"prior Native26 complete adoption",B.prior_adoption);
  const obs=read(D.observation,"Root actual observation",B.actual_evidence.observation);
  const observedInput=read(D.observer_input,"Root actual observer input",B.actual_evidence.observer_input);
  const rb=read(D.member_readback,"complete current-member readback",B.actual_evidence.member_readback);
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
  exact([B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.original_job_log_requests],[1,1,1],"separately Root-bound current Native27 invocation accounting");
  exact(priorAdoption.prior_native17_observer_execution,B.prior_native17_observer_execution,"prior Native17 exact adopted invocation accounting");
  exact([B.prior_native17_observer_execution.actual_observer_invocations,B.prior_native17_observer_execution.complete_results,B.prior_native17_observer_execution.original_job_log_requests],[1,1,1],"prior Native17 one awaited observation and one retained result");
  exact(priorAdoption.prior_native16_observer_error_history,B.prior_native16_observer_history.error_history,"prior adoption retains exact Native16 host-error history");
  exact(priorAdoption.prior_native16_ratification,B.prior_native16_observer_history.ratification,"prior adoption retains exact Native16 ratification");
  exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native26 adoption");
  exact(plan.prior_actual_authority.ratification,B.prior_native26_ratification,"plan immediate Native26 ratification");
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
  exact(priorAdoption.observer_execution,B.prior_native26_observer_execution,"prior Native26 exact adopted observer execution");
  exact([B.prior_native26_observer_execution.actual_observer_invocations,B.prior_native26_observer_execution.complete_results,B.prior_native26_observer_execution.original_job_log_requests],[1,1,1],"prior Native26 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native26_data_adopter_history,B.prior_native26_data_adopter_history,"complete prior Native26 data-adopter history");
  exact(plan.prior_actual_authority.native26_publication_history,B.prior_native26_publication_history,"complete prior Native26 publication history");
  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[4,5,1,0],"prior Native26 complete mixed partition");
  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"prior Native26 complete dispositions");
  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["e4984ca008c12ff45ba913302fcaa36e6c156449","42ae994aa147bee5ef5730fd82082eef60972294","d3261c226a98fb0c1a1a4e09a1bc4924023759e8","a9b44d775da373fc12a97b6cd97746e72bda79ff"],"prior Native26 four admitted identities");
  exact(priorAdoption.rejected_sources.map(r=>r.source.git_blob),["69887b64608e4b069a988865ddf80beb6555bfc6"],"prior Native26 exact rejected Signs source");
  exact(priorAdoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false]],"prior Native26 rejection consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native26 explicit empty scope "+k);
  const priorRatification=read(D.prior_ratification,"prior Native26 actual ratification",B.prior_native26_ratification);
  exact([priorRatification.providers,priorRatification.current,priorRatification.adoption],[B.prior_providers,B.prior_consumption,B.prior_adoption],"actual168/current1089 immediate authority");
  exact(priorRatification.prior,B.prior_native25_zero_entry_history.unchanged_authority,"prior Native26 retains actual Native24 authority");
  exact([priorRatification.execution.actual_observer_invocations,priorRatification.execution.complete_observer_results,priorRatification.execution.original_log_requests,priorRatification.execution.actual_adopter_invocations,priorRatification.execution.complete_adopter_results,priorRatification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native26 exact original and data execution");
  exact(priorRatification.adopter_actual_receipt,B.prior_native26_data_adopter_history.receipt,"exact prior Native26 actual data receipt");
  exact(priorAdoption.prior_native24_data_adopter_history,B.prior_native24_data_adopter_history,"prior Native26 retains complete Native24 reset history");
  exact(priorAdoption.prior_native25_zero_entry_history,B.prior_native25_zero_entry_history,"prior Native26 retains separate Native25 zero-entry");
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
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy168 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"fixed original origin");
  exact([prior.schema,ledger.schema,priorAdoption.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption],"unchanged baseline schemas");
  exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[168,168,86736088],"actual168 baseline");
  exact(prior.adoption,B.prior_adoption,"baseline original adoption");
  exact(prior.current1089,B.prior_consumption,"baseline consumption authority");
  exact(plan.baseline.actual168,B.prior_providers,"plan baseline168");
  exact(plan.baseline.current1089,B.prior_consumption,"plan baseline1089");
  exact(plan.baseline.native26_adoption,B.prior_adoption,"plan current Native26 admission");
  exact(prior.retained_actual164,plan.baseline.actual164,"literal retained actual164 authority");
  exact(priorAdoption.prior_actual164,prior.retained_actual164,"prior adoption retained actual164");
  exact(plan.baseline.held_base_safety_adoption,B.prior_held_base_safety_adoption,"plan separate held BaseSafety admission");
  exact(priorAdoption.prior_held_base_safety_adoption,B.prior_held_base_safety_adoption,"prior Native24 retained held admission");
  exact(plan.baseline.native12_adoption,B.prior_native12_adoption,"plan retained Native12 authority");
  exact(priorAdoption.prior_native12_adoption,B.prior_native12_adoption,"prior Native24 retained Native12 authority");
  exact(plan.held_base_safety_actual_authority.adoption,B.prior_held_base_safety_adoption,"exact separately qualified source and corrected-type origin");
  exact(plan.held_base_safety_actual_authority.source_consumption_delta,0,"held qualification consumes no additional source");
  require(Array.isArray(ledger.excluded_source_ids)&&ledger.count===1089&&ledger.excluded_source_ids.length===1089&&new Set(ledger.excluded_source_ids).size===1089,"exact unique prior consumption");
  require(Array.isArray(prior.providers)&&new Set(prior.providers.map(r=>r.module)).size===168,"unique prior modules");
  exact(prior.providers.reduce((n,r)=>n+r.object.bytes,0),86736088,"prior object total");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact observed input schema");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){
    const d=observedInput.documents[name];native[name]=read(d,"native "+name);refs[name]=d.pin;
  }
  exact(obs.schema,"P196_FINITE196_NATIVE27_OBSERVATION_V1","observation schema");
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
  exact([custody.schema,custody.status,custody.run_id,custody.job_id,custody.head],["P196_FINITE196_NATIVE27_ROOT_CUSTODY_V1","ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE",B.origin.run_id,B.origin.job_id,B.origin.head],"Root current custody");
  for(const name of ["run","jobs","result","inventory","activation"])exact(custody.documents[name],refs[name],"Root authenticated "+name);
  require(custody.complete_current_member_access===true&&pinOK(custody.original_job_log),"complete Root byte custody");
  exact(native.result.inventory,refs.inventory,"result inventory pointer");
  exact([native.result.run_id,native.result.head],[B.origin.run_id,B.origin.head],"result origin");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE27_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"original inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"full current inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"observer read every current member");
  exact([rb.schema,rb.status,rb.inventory],["P196_FINITE196_NATIVE27_ROOT_MEMBER_READBACK_V1","ALL_CURRENT_NATIVE_MEMBERS_WHOLE_READ",refs.inventory],"exact complete current-byte readback");
  require(Array.isArray(rb.rows)&&rb.rows.length===inv.files.length,"complete readback cardinality");
  exact([rb.member_count,rb.unique_blob_count,rb.total_bytes],[inv.file_count,inv.unique_blob_count,inv.total_bytes],"readback totals");
  exact(custody.acquisition.whole_current_member_readback,D.member_readback.pin,"Root authenticated exact readback document");
  exact([rb.origin.run_id,rb.origin.job_id,rb.origin.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"readback original origin");
  exact([rb.physical_checkpoint.commit,custody.acquisition.physical_checkpoint.commit,inv.raw_tree],[B.actual_evidence.physical_commit,B.actual_evidence.physical_commit,B.actual_evidence.raw_tree],"readback physical original bytes");
  exact(rb.physical_checkpoint,custody.acquisition.physical_checkpoint,"complete Root physical checkpoint identity");
  exact(custody.acquisition.physical_stage_readback,B.actual_evidence.physical_stage_readback,"nested Root physical stage authority");
  exact(rb.physical_stage_readback,B.actual_evidence.physical_stage_readback,"exact physical stage readback authority");
  require(/^[0-9a-f]{40}$/.test(rb.physical_checkpoint.commit),"physical current-byte commit");
  exact([physicalReadback.schema,physicalReadback.status,physicalReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"whole physical placement verification");
  exact([physicalReadback.commit,physicalReadback.tree,physicalReadback.parent,physicalReadback.paths],[rb.physical_checkpoint.commit,rb.physical_checkpoint.tree,rb.physical_checkpoint.parent,rb.physical_checkpoint.paths],"exact physical checkpoint readback origin");
  require(Array.isArray(physicalReadback.checks)&&physicalReadback.checks.length===physicalReadback.paths,"complete physical placement cardinality");
  const physicalPaths=new Map();
  for(const row of physicalReadback.checks){require(typeof row.path==="string"&&!physicalPaths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched physical placement");physicalPaths.set(row.path,row.sha);}
  const rawPrefix=plan.checkpoint_root+"/original/raw/";
  exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).length,inv.file_count,"exact raw-prefix physical cardinality");
  for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"physical original placement "+row.path);
  for(const row of rb.rows){require(row.encoding==="utf-8"||row.encoding==="base64","explicit current-member encoding");if(row.encoding==="base64"){exact(rb.physical_checkpoint.commit,B.actual_evidence.physical_commit,"binary whole-read global physical commit "+row.path);exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"binary exact physical placement "+row.path);}}
  exact([custody.acquisition.complete_current_members,custody.acquisition.unique_current_blobs,custody.acquisition.current_member_bytes,custody.acquisition.raw_tree,custody.acquisition.raw_tree_matches_inventory],[inv.file_count,inv.unique_blob_count,inv.total_bytes,inv.raw_tree,true],"exact complete Root current-member acquisition");
  exact([observerReceipt.schema,observerReceipt.status],["P196_FINITE196_NATIVE27_ACTUAL_OBSERVER_RECEIPT_V1","ONE_ORIGINAL_OBSERVER_CALL_COMPLETED"],"actual original observer receipt");
  exact([observerReceipt.observer,observerReceipt.plan,observerReceipt.peer,observerReceipt.input,observerReceipt.result,observerReceipt.current_member_readback,observerReceipt.custody,observerReceipt.physical_readback],[B.observer,B.plan,B.observer_peer,D.observer_input.pin,D.observation.pin,D.member_readback.pin,refs.custody,D.physical_stage_readback.pin],"exact complete actual observer receipt custody");
  exact(observerReceipt.physical_checkpoint,rb.physical_checkpoint,"actual observer physical checkpoint");
  exact([observerReceipt.actual_observer_invocations,observerReceipt.complete_observer_results,observerReceipt.original_job_log_requests],[B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.original_job_log_requests],"original observer execution is receipt-bound");
  exact([observerReceipt.actual_adopter_invocations,observerReceipt.native_or_provider_replays,observerReceipt.old_original_endpoint_requests],[0,0,0],"original observer receipt precedes data adoption without replay");
  const members=new Map(),seenReadback=new Set();
  for(const row of inv.files){require(typeof row.path==="string"&&!members.has(row.path)&&pinOK(row.pin),"unique exact original member");members.set(row.path,row.pin);}
  for(const row of rb.rows){require(members.has(row.path)&&!seenReadback.has(row.path),"one readback per original member");seenReadback.add(row.path);exact(row.pin,members.get(row.path),"readback expected "+row.path);exact(row.whole_read,true,"Root complete actual-byte match "+row.path);}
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
  if(consumed.length)exact(obs.restored_providers,168,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===168,"preentry restore scope");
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
  const totalProviders=168+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1089+consumed.length,"only actually consumed fresh identities added");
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
    schema:"P196_FINITE196_NATIVE27_ROOT_ADOPTION_V1",
    status:obs.complete_batch?"VERIFIED_COMPLETE_NATIVE27_PARTITION":obs.status==="VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"?"VERIFIED_NATIVE27_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY":"VERIFIED_INCOMPLETE_NATIVE27_OUTPUT_WITH_EXACT_CONSUMPTION",
    origin,inventory:refs.inventory,custody:refs.custody,observer:B.observer,observer_plan:B.plan,
    observer_input:D.observer_input.pin,observer_result:D.observation.pin,observer_peer:B.observer_peer,
    actual_observer_invocations:B.observer_execution.actual_observer_invocations,
    complete_results:B.observer_execution.complete_results,original_job_log_requests:B.observer_execution.original_job_log_requests,
    observer_execution:copy(B.observer_execution),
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
    original_provider_count:168,provider_count_after_admission:totalProviders,
    prior_actual168:B.prior_providers,prior_adoption:B.prior_adoption,
    prior_native12_adoption:B.prior_native12_adoption,
    prior_held_base_safety_adoption:B.prior_held_base_safety_adoption,
    prior_provider_scopes_unchanged:true,new_original_object_bytes:newBytes,provider_recompilations:0,
    physical_checkpoint:{commit:rb.physical_checkpoint.commit,raw_tree:inv.raw_tree},
    physical_readback:D.member_readback.pin,binary_full_readback:D.member_readback.pin,
    qualification:"Only original source+full-type PASS candidates are admitted. Rejected, unresolved, explicit-uninvoked and zero-entry records remain distinct. No result or partition completion is inferred.",
    historical_native11_pre_entry:copy(B.historical_native11_pre_entry),
    global_status:copy(priorAdoption.global_status),
    closed_original_routes:copy(priorAdoption.closed_original_routes),
    additional_prior_closed_routes:copy(priorAdoption.additional_prior_closed_routes),
    native27_route_owner:"Root alone owns route closure; this data-only helper performs no original endpoint, observer, native or ref action."
  };
  const adoptionDoc=wrap(adoption);
  const current={
    schema:"P196_CURRENT_ORIGINAL"+ids.length+"_CONSUMPTION_V1",
    status:"ROOT_ADOPTED_CURRENT_EXACT"+ids.length,
    prior_context:B.prior_consumption,prior_count:1089,native27_adoption:adoptionDoc.pin,
    native27_observation:D.observation.pin,native27_inventory:refs.inventory,
    entered_native27:consumed,entered_native27_count:consumed.length,native27_uninvoked:uninvoked,
    native27_unresolved:unresolved,native27_no_source_entry:notEntered,
    excluded_source_ids:ids,count:ids.length,
    ordering:"SORTED_UNION_PRIOR1089_AND_EXACT_NATIVE27_SOURCE_CONSUMED_MARKERS",
    source_or_provider_or_audit_execution_by_author:0,historical_registry_or_ledger_writes:0,original_endpoint_requests:0
  };
  const currentDoc=wrap(current),providers=[...prior.providers,...admissions];
  exact(providers.slice(0,168),prior.providers,"first168 complete rows remain literal");
  require(new Set(providers.map(r=>r.module)).size===providers.length,"no qualified module replacement");
  const pool={
    schema:"P196_ACTUAL"+totalProviders+"_QUALIFIED_PROVIDER_TABLE_V1",
    status:obs.complete_batch?"ACTUAL_COMPLETE_FINITE196_NATIVE27_PARTITION_ADOPTED":"ACTUAL_VERIFIED_PARTIAL_FINITE196_NATIVE27_EVIDENCE_ADOPTED",
    retained_actual168:B.prior_providers,adoption:adoptionDoc.pin,
    ["current"+ids.length]:currentDoc.pin,
    providers,counts:{prior_qualified:168,new_source_and_type_admissions:admissions.length,providers:totalProviders,total_object_bytes:86736088+newBytes,new_object_bytes:newBytes,new_public_types:admissions.reduce((n,r)=>n+r.public_types,0),new_ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)},
    binary_full_readback:{prior168:copy(prior.binary_full_readback),native27:D.member_readback.pin},
    qualification:"First168 provider rows are literal. Only exact actual Native27 source+full-type admissions are appended. Rejected, unresolved and uninvoked sources are not providers; no old proof/type credit is enlarged."
  };
  exact(pool.providers.reduce((n,r)=>n+r.object.bytes,0),pool.counts.total_object_bytes,"derived total object bytes");
  const poolDoc=wrap(pool);
  return{schema:"P196_FINITE196_NATIVE27_ADOPTION_BUILDER_RESULT_V1",status:"DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc},counts:{prior_providers:168,admitted:admissions.length,providers:totalProviders,entered:consumed.length,rejected:rejected.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,exclusions:ids.length,new_public_types:pool.counts.new_public_types,new_ordered_audits:pool.counts.new_ordered_audits},complete_batch:obs.complete_batch,execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},root_action_required:"Root alone reviews, publishes and adopts these derived immutable documents."};
}
