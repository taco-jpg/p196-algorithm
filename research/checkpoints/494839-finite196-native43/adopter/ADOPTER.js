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

const NATIVE34_ADOPTION_BINDINGS={"schema":"P196_FINITE196_NATIVE34_ADOPTION_BINDINGS_V1","plan":{"git_blob":"b66747af1020d87d76e4a6c2bdef3e364c7d620f","bytes":404664,"sha256":"da0078fc92ff09d96a1550843f64e2d64d18e3c8dd6d115b92bf95d9586b713b"},"observer":{"git_blob":"757c039a5c77f2fa96421f462982375c402f8d4f","bytes":29366,"sha256":"7bbb7d014ed2b970976d8b77ab891b354cc349f1b815de64b18e769bd5d2bd94"},"observer_schema":{"git_blob":"81e8f8377f8a061cdb5d1454417c6fb10771f31d","bytes":8602,"sha256":"99697c0dea72341952d457d9e254cab67159d106730226b462a1eac42af28375"},"observer_peer":{"git_blob":"593b1487c3dbbd94f99d70c6070b8730b3bd1e75","bytes":2160,"sha256":"60ceac52001bd1d18046ea5c9eb909ea09cd080eee7ec2aad7a6879a491c77fe"},"prior_providers":{"git_blob":"7f32f927023d9216a707089157d6717bcbcc5702","bytes":904918,"sha256":"976500d6f7da63d3c8f144ac96589d61c67a0e4fa1b81712c4824d8a73e39fc0"},"prior_consumption":{"git_blob":"ab0498133771babb3e7d6b86ed26e20ef0a2606b","bytes":57539,"sha256":"065c9754142d6cdcd7cf3b324c0da20706c0b9b66f4419526f50be67c8c4ccf9"},"prior_adoption":{"git_blob":"e191f729c0288be5db6088278b9d73318d67f1d7","bytes":93965,"sha256":"e0ecca6ced092c49fb29bf8fc6513d75a694cc5c2be4b73b4612b8ddac3a50d3"},"origin":{"run_id":53246998944,"job_id":164895268444,"head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","stage":"086d7eb2d3838f3eadda07e191a174e11d95ced2","attempt":1,"run_number":1},"expected_counts":{"copied_providers":192,"copied_object_bytes":103566304,"new_sources":5,"source_bytes":74469,"drivers":5,"driver_bytes":9305,"public_types":14,"ordered_audits":14},"parent_schemas":{"providers":"P196_ACTUAL192_QUALIFIED_PROVIDER_TABLE_V1","current":"P196_CURRENT_ORIGINAL1125_CONSUMPTION_V1","adoption":"P196_FINITE196_NATIVE32_ROOT_ADOPTION_V1"},"historical_native11_pre_entry":{"closure":{"git_blob":"b2c7ec06304b93204cb5f67e1b79aa5426443d37","bytes":6495,"sha256":"d8eb74a4a965ac99fd75702745bde8023c0c2954952e3259fe91739a29514805"},"status":"CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY","source_entries":0,"type_entries":0,"admissions":0,"consumption_delta":0,"actual_observer_invocations":0,"retained_authority":{"adoption":{"git_blob":"737545e4e9212e2675baa2e8200ed6d2d9ca96b9","bytes":51744,"sha256":"da02b2ba7f2a373e984dd22d21168e2f24ab9bb8e95fc3854f82b37b7aac869a"},"actual127":{"git_blob":"4f02b3f52166e8990e2f20c9f2b2892ade9b0f28","bytes":524384,"sha256":"c43a7e877c601875faf7708c5a6f4b4615ec16ea6aa0c7398654c8672b5746da"},"current1033":{"git_blob":"708a03f97f0c1bbef749111990714e67cd05c71a","bytes":52313,"sha256":"20874ead933eef365025266a2bae914444ad63896c9b21e06838a8218d721665"}},"all_selected_sources_remain_unentered":true},"prior_native12_adoption":{"git_blob":"2e001c14b733a1586bbc3c59a88cf0d230514521","bytes":36316,"sha256":"9cd2bef2690fa0ac4edb1e3d8e043e2e61645ca2b15592bb1b0899d1b3104031"},"prior_held_base_safety_adoption":{"git_blob":"18824a3472d6f46ea179a80c35663500ea47acee","bytes":22204,"sha256":"1adbadc1c7a391d15690dae59f4f89e034fe54380f16716f7602b1f70e70040c"},"actual_evidence":{"observation":{"git_blob":"4c46e3265afcf10e7d2c76f8a5bb8385cf2ba326","bytes":89131,"sha256":"41c468f0b67332ca60a7e734e2f9228b22cf1f49e7ed7e41056f97c4a07ec22f"},"observer_input":{"git_blob":"f8a41047480779a0a5e254b0555695b6e1e99519","bytes":43551,"sha256":"a9c756b49d1f70635a09049d6e934277ce384ad88421ab6a01574e54f4157ec1"},"member_readback":{"git_blob":"4dd3404db841923d4f0a758b630483845da20120","bytes":19641,"sha256":"de5392da8a3f0b94a2656f63eed440452e498e5926faaaaca90ffc845d99e992"},"custody":{"git_blob":"b020cb577e4cbed1df93d58bbdb513eea7c64c7f","bytes":3193,"sha256":"8c9d05b92cf929f9b192d68401d462d82be8e1a175de162f9d9b5b6b6c0f08f6"},"physical_stage_readback":{"git_blob":"f50863a5bdece7e50c8a5c4cd8d345b9f6db2ab8","bytes":24393,"sha256":"8595db4a66d8ee1ec036025288720e32103e66dbdb8f90ce3270270030c05498"},"observer_receipt":{"git_blob":"8a396962874ef27d826b979784de043f551b7996","bytes":2730,"sha256":"d95881d0a79e9ea52a814ade0b7c95fe183664c8a0b8ebc1d696bd900fbe7c28"},"observer_entry":{"git_blob":"5e23c273edf7402504a2c8b8be7ec5ffd9a96376","bytes":1164,"sha256":"bcf7ca0b5f463c6a216d21d756477c6b257d60dba9bc4d7e283d2438bc587939"},"original_log_receipt":{"git_blob":"7c1bb95d8e5314a046ef49da3e6d1d0be6b963d6","bytes":687,"sha256":"ee3d2b2504b5f0da8200a06b832ea2c3aaee102d3e94cd3ae2f3d6301d3bbbe1"},"original_log_entry":{"git_blob":"9affde6cd571b21465da07730be83a33630af625","bytes":312,"sha256":"75f1d942b20ace67ac9a55d38274a18ac644b2145456aa1c3e840d3e950fdc16"},"raw_tree_metadata":{"git_blob":"8a7c0e7ad9f19fa8068929b1c0594665da88947e","bytes":21576,"sha256":"2a292f0b46aaf49a75fdd703297575c1b462e4032e5e9e026a4f908192212f6b"},"physical_commit":"f619c1585de249489301914affebd67529fd4aee","raw_tree":"8b6c866d8beecf6ca61026d3672a5f2bddcc4ed3"},"observer_execution":{"actual_observer_invocations":1,"complete_results":1,"valid_results":1,"original_job_log_requests":1},"prior_native16_observer_execution":{"actual_observer_invocations":2,"complete_results":1,"original_job_log_requests":1,"first_invocation_status":"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE","first_invocation_completion":"NOT_ASSERTED","invalid_serialization":{"git_blob":"0967ef424bce6791893e9a57bb952f80fd536e93","bytes":3,"sha256":"ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"}},"prior_native16_observer_history":{"observer":{"git_blob":"ff0d8877452e0e2e1b3f5e60d5b1105b4d207a24","bytes":29366,"sha256":"01b382470205df761af52ba423549117c15d60f01e8a7d8cc2d7d8bc6587b8f9"},"plan":{"git_blob":"0c2253aa9c204ec2b66b2882ec1419aa23f36c3b","bytes":199180,"sha256":"66935364388ba11ee46d2942162ce33687d41fb042a49d98dd16ed6160edf7a6"},"input":{"git_blob":"e5cc0fc760b0433c7d93097352f3cbaea6dcb622","bytes":41191,"sha256":"8f74217b4d397cd68da02f0afec94beacca6eaec7cc7ad83782d277e67436785"},"valid_observation":{"git_blob":"c3385d0d457f3556ba036fcec99f566839d50c08","bytes":89029,"sha256":"40cd48ea1b06a4635a27cd81f2b4a19f8da5f08c87ee5a46ec84cae182f4d8ea"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"},"ratification":{"git_blob":"4d837c8e839728dc9bf1c096d27c7f9984caad6c","bytes":3897,"sha256":"4447609be3ab827a1421101e92e682ccd413fdbaa3f1aefd568ad2a015b7fc44"}},"prior_native17_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native17_ratification":{"git_blob":"b257cd6900e2b524fa525d7d11575f766068309f","bytes":3724,"sha256":"42bfb8ee5a499ef565c48d0037e4489fc86da037ae4983d6ec2f1504e0356f7e"},"prior_native18_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native18_ratification":{"git_blob":"4c893c6a850becf69f18b2ca03cc345866f2bcb0","bytes":4057,"sha256":"c93e30e06af69a501754e8c62d5ba3bbaef98df5c4f9faaf201b2fc541cff10f"},"prior_native19_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native19_ratification":{"git_blob":"5d7cae83d7adfbabef03ec04eed0755036ad6c1c","bytes":3985,"sha256":"d2d75033eeab0036323ac3b6a033f58d52378e2e4f28850c9bba2148ccfba91d"},"prior_native20_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native20_ratification":{"git_blob":"657d6c000f8f4923c84dda6c8cdc3bd4a2955bf7","bytes":4696,"sha256":"9270d0b9f4683c1a017b8c5ff379b4629221f1b8f599a5c8ebe2d5871e24d323"},"prior_native21_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native21_ratification":{"git_blob":"b2fe4f45c4086850145ffdfe8e282f10ec8ec039","bytes":6056,"sha256":"b34726bd01aee22d88dddff1943561a8595c75c09826ba50eff302cc196a43e0"},"prior_native22_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native22_ratification":{"git_blob":"ce506f15df7d2e8ca019f88652f61231b589356e","bytes":5402,"sha256":"2c417177fd5a4e5a75a415da357f187af41aa6cdbeebb312059f6c797dd74c7b"},"prior_native23_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native23_ratification":{"git_blob":"3ae00d0e092328b95a13249ba4ff5b257f083779","bytes":6008,"sha256":"8d79fee9fa9a38b0264c5e6d5d5d81245847093be62103e74bad2bd074a87e40"},"prior_native23_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"activation_receipt":{"git_blob":"4032717e17b1db7d9d83ff2beb39b6894cb14d0e","bytes":3863,"sha256":"cee75369c025fa003844a29e5c26367668fe5da35c5f30656d45f63f6e16e2f8"},"lost_CAS_no_entry":{"git_blob":"7f8c92af2f650c1c391c8acf081c232ad6500737","bytes":1001,"sha256":"7d179abe8249939286003b57970e9ed74f7121e8e70050ef470ce14fee585856"}},"prior_native24_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native24_ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"},"prior_native24_data_adopter_history":{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}},"prior_native25_zero_entry_history":{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false},"prior_native24_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}},"prior_native26_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native26_ratification":{"git_blob":"5a8cae0bb3626bc63570f8623c7d649739bd6e56","bytes":14858,"sha256":"36b4e4e212fc50593863489755dfa17a49e5f1d858046dc62e1ab2ebb62e0513"},"prior_native26_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"3c35917a3f611dc2dfa61d035e6073efec3c7e78","bytes":1860,"sha256":"5fa47fc8f16121ee7c0c74436b94e6acd4f8aa124847677703b80cc101dd2c61"}},"prior_native26_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"306eec71390a486e5002ca44df56e8d3b5ca5775","bytes":4056,"sha256":"b239f8b6f92c160156b3733f536737791542f0a03628c75a1cb95668ae4bcff8"}},"historical_native24_adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"prior_native27_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native27_ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"prior_native27_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fa89b161b05a75a42dc46076c299c0d6ef900a52","bytes":1950,"sha256":"8ddcd1fabfdb803072c2a0364b037bcd067df9793534ae4d2205781af60d512a"}},"prior_native27_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"origin":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}},"historical_native26_adoption":{"git_blob":"6e0d52122235e2740dc67e5e5da6d041aea0c832","bytes":74256,"sha256":"acd42a2e486693f349d3247e12a0c726d92bc6f3022265ed0c5919d22a37c2cd"},"prior_native28_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native28_ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"prior_native28_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fdfccf2a90314687ac42af5ffd28cbe3bc878a3f","bytes":2014,"sha256":"c7afb3cb417c56ebdb20aec6ef297912fca763aab3b14a450b7b296c36e663a2"}},"prior_native28_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"origin":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}},"historical_native27_adoption":{"git_blob":"78826c7bff553ec8756c1a9eb7ebd97258d77418","bytes":65174,"sha256":"673dd9a230b2bf7a830bd0bd4469043ea3d9ba6a6a3889f45a42d4f77c73bf4a"},"actual_physical_checkpoint":{"commit":"f619c1585de249489301914affebd67529fd4aee","tree":"bc2dfa81c835e243f4c4c382ffdb58669b6e89c8","parent":"2ea1169e0d1ad8dfea8ca0836f0af73b4bdf52bb","paths":126},"actual_member_prefix":"research/checkpoints/494839-finite196-native34/original/","prior_native29_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native29_ratification":{"git_blob":"cf601f9d9a09176e7c9e8081828df4ba4cd70d99","bytes":50596,"sha256":"ec5021b142cabe9fbe55148706669af0c4f118e4388dac5b3884688a711071f7"},"prior_native29_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"0fcb517056abbef54111d338b5840cbe8d6f40f6","bytes":2398,"sha256":"3abd61f6c67f774a33753ac906d924bfb0247eeb4946b92895d820a94b2ffef1"}},"prior_native29_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"ae73cf14d249530ede3e43f4dbc67281bb0ad4a8","bytes":1843,"sha256":"f0a4edfc4eadc2e8758ae48159ecd0c87602ac05a0ff69d05704ec2be5d403c9"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"35254a0496051e04b74228aa75402744d83ec5b5","bytes":349,"sha256":"e699ce6c06d6d0a260834c47fe013a1de3fa9d98bb12729c8276505b579399b1"},"activation_receipt":{"git_blob":"2d0c311192a59b807505f23a380c042f60ed36eb","bytes":2697,"sha256":"7f5fb6fb0cc3289200262c0b4dfc9200779354219710159f4ba79066480e3e62"},"canonical_path_readback":{"git_blob":"fc0a09d1767f0fe84564c5e9147cc0feb8739ae4","bytes":1369,"sha256":"7932477c626d1e4de7888d9ed7a82c69ff8ff56b920e2769e3bfff13587afda7"},"qualification":"The first call failed on a read-only uppercase-path lookup before activation creation. Root added the identical controller blob at the already-required uppercase path. The second publisher call created the sole original native activation; no compiler replay occurred."},"historical_native28_adoption":{"git_blob":"f09d7ee1111db9b04831cbc8e6328efc01042000","bytes":65653,"sha256":"24658d4272f9a31689c11b4fa9fffb207d24319a1a711dea855c777036db153e"},"control_publisher":{"git_blob":"5b54da48c35331876f808941b5f231bb3432771c","bytes":5163,"sha256":"2a16b0a61bea5cab9ede659a41e7f35fbb7340f913db0a41dffe82e9df9f89cf"},"observer_interface":{"git_blob":"93b358641682118f36c004aa928aebbebad8ccee","bytes":37044,"sha256":"36be043ebd2b5123ce8473d67b9c8ee6be5e6d6704e4a7b2ad15109199a5351c"},"historical_native29_adoption":{"git_blob":"e5fb1b1d7f6da1840294872fd4c2e282f1a18422","bytes":127527,"sha256":"17b6cfa949e4369bccc4d2ae14653b9b4d30c1ac11365c92617073d6852d436a"},"prior_native30_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native30_ratification":{"git_blob":"f2ca998e11cfce605a716f6e94e87f813f6d18d2","bytes":40806,"sha256":"607e58bcf9a63f59eb5f4f2c72e064a57bb70e26f60811eee3aa6a0b3a4605b5"},"prior_native30_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"d428dec337ec71c69ee86b56a640599db619af81","bytes":2433,"sha256":"ed25deeaba8d1b4d0953f23562c72ab369e4c1314a52f850cc9e117e5b4373c4"}},"prior_native30_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"04faf0c46016a1d14883d29cb5003e07052c8c81","bytes":2916,"sha256":"eac93167a72e182b4a895493b8c1967f8aa511a718fb383a96cdf500b41755a1"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"4bf40d6e7825cc3f1b465944b2a6536f6c959979","bytes":349,"sha256":"5fef2733308733afeea838f7edea7f0bcdbaa3b44148a1a36478ac719936cf1c"},"activation_receipt":{"git_blob":"648678119768f85f38b6784c7630dcebbcb3ad89","bytes":4823,"sha256":"4000b5661ffdbb5f6b8363295529c4ca02f45415150c3e76d774ceef78c66843"},"initial_stage_checkpoint":"ca4462d51a299246bc5b7ade12570d35508683ce","initial_stage_readback":{"git_blob":"cdd61922caa7e2468617020b835f013302d5c7dc","bytes":7883,"sha256":"4ae296a8c3c8c612c6c473b2b34d54103d048c715269d04f78063c3342fb2f9c"},"first_failure_actual_parent":"3224640daa93eb84b2ab8f4abde696312d94cd32","actual_activation_parent":"5cd543ebca036632f84377b02bbb2fac254fad80","actual_parent_checks":[{"name":"controller","path":"research/checkpoints/494839-finite196-native30/CONTROLLER.py","pin":{"git_blob":"080c8d5a6b85a9a93c499ae7c1eb1bb683bd85dd","bytes":367131,"sha256":"2cde231693ad358abebb110798f26f3e161552a9b0db84797230f63c25c2f164"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native30/MANIFEST.json","pin":{"git_blob":"69699e1b2e12e88fd999080a7e7d4d31b80b184a","bytes":120984,"sha256":"9828517b78476026e5fd6665efa622f7dc4583ed969d8b422544624cc22b439c"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native30-once.yml","pin":{"git_blob":"b9b3f8e6c2405a26148b01ef7c62a544bb6ede6b","bytes":2733,"sha256":"ef3e2da2c9dddfb8e88f06567494522b441f3a4d7363005dec49b53c4879974d"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native30/PEER.json","pin":{"git_blob":"c75f9a09fed7378cf8b6d31bd4dfc54eade3cba7","bytes":7183,"sha256":"605bd9fd6e2fdac6607e789056c832d0168be96c84c853a74eda39e30ce25030"}},{"name":"release","path":"research/checkpoints/494839-finite196-native30/ROOT_RELEASE.json","pin":{"git_blob":"91eb20a9118753d365a23bc8cc52a170e5a4ec43","bytes":7906,"sha256":"131fe41c33fea6e087138f523b89dd6dd2822a54173e84ce87713a847a301186"}},{"activation_absent":true}],"qualification":"The first publisher call stopped at a read-only controller content fetch before any activation, tree, commit or ref creation. Root then read and hash-matched all five immutable files at that same first parent. The unchanged second publisher checked the five exact controls and absent activation at the later actual parent, then created the sole original native activation. Initial checkpoint and actual activation parent remain separately identified; no compiler replay occurred."},"actual_summary":{"status":"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","comparisons":826,"findings":[],"selected_sources":5,"restored_providers":192,"source_dispositions":[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"95f931e38b8907dd483605fd1ab61492a3323811","bytes":23184,"sha256":"aafa5a79a90ba30b5c2495207a38b3bde597d8cd8dfe4f5a46b94faa90b506dc"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":4,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"763f5d618b19a896d14ce171aba05cf6829102e8","bytes":9698,"sha256":"d6e33daa77c90dd6de5670ac5e51aa78c10abc643a5f8503ec5e65dd681f6f73"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false}],"candidate_indices":[0,1,2],"candidate_modules":["P196.OriginalMotifNineProductiveContraction","P196.OriginalMotifNineLongCapReturnedObstruction","P196.OriginalMotifScalarRightPeelObstruction"],"admitted_source_candidates":3,"full_type_candidates":7,"ordered_audit_candidates":7,"member_count":64,"new_candidate_object_bytes":2124296},"historical_native30_adoption":{"git_blob":"82b5da4b5fa5f90b296a81417ec2744785229e2b","bytes":95914,"sha256":"73559de41b9a37749b88b247bb0eba4805d993f2248083d0c3a905579ab6cd88"},"prior_native31_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native31_ratification":{"git_blob":"542c111e2ab9176af5f3a49d3f2abb74261b1470","bytes":34027,"sha256":"833c0c4fb4c647847566af6ac2dd158f8c1143ec0f6e7db01b6ed9f51a6be339"},"prior_native31_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"33a964c143801c95e67425da10af7cc9ba7e8e59","bytes":2609,"sha256":"84ddc94d91d5f234a5633fa0d8994213f7beb5dfc67ca11432f1f42692c8d345"}},"prior_native31_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"publication_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"initial_stage_checkpoint":"23dcbffd5b3de3e038ceca60e449f0ba292ea38e","initial_stage_readback":{"git_blob":"f18073170a15a216425a56a6f2bf4ae57d5e65cc","bytes":26707,"sha256":"053a6266c5c2c86e7db1918480f5bab71d770c7f836a7ee900238b765d8eb730"},"actual_activation_parent":"93bdab2b34b7ec889b3dabe8779c705158588d4c","actual_activation_head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"a3b48cc28ed214a23275fddcde282fe42af21195","bytes":5163,"sha256":"e57a9105aa9904dd3eced8feb519c15f59abbaafe277a7f3b31543ededfc76a0"},"returned_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native31/CONTROLLER.py","pin":{"git_blob":"c8d5a19d878a664e0b3cf0c8098a637ac1cf438e","bytes":411837,"sha256":"fb5e7f9fb6821017af4d48fd73bf8cfda9aeec5852e46cf66ec02211f8884f61"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native31/MANIFEST.json","pin":{"git_blob":"d85672c468e9d4b87161de53412ac6f2f623ad35","bytes":120195,"sha256":"a7b1ddb08eded3f35691b91f8d4dff7d3d2f07b7eb69f1bc4a2b5920b5c31393"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native31-once.yml","pin":{"git_blob":"c55ae459f4e1287297116a4c14131a1006652bae","bytes":2733,"sha256":"79fdf9c100d9fb6e0b33b62a06f0caa03e87981088c49800c560f90e7a3b504a"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native31/PEER.json","pin":{"git_blob":"87f962ccaf87a9ca34d550f3abaee6c74d3c4b0d","bytes":10607,"sha256":"c5a9c541acdac64f4bc8f32edf0da6bbc6b4ac6a408c268ee452afb703064b7c"}},{"name":"release","path":"research/checkpoints/494839-finite196-native31/ROOT_RELEASE.json","pin":{"git_blob":"b34badb2d08fe04ab679816a3bc011b14215a32e","bytes":8025,"sha256":"b0b72286643c25815ddfa05284eddefa0dc1f36bf01222c66b0f41db5893ea6b"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP743 and the later actual activation parent remain separately identified. No publication failure, retry or second publisher call is inferred."},"prior_native32_observer_execution":{"actual_observer_invocations":2,"complete_results":2,"valid_results":1,"source_specific_invocations":1,"source_specific_complete_results":1,"original_job_log_requests":1},"prior_native32_ratification":{"git_blob":"0df945e34d692a437cacb3e0ea41e343b8fe9a48","bytes":33099,"sha256":"0e096c2007ba05bbc7a122be06a7402b9b5fabccb241ea134b2c5c032a3009d4"},"prior_native32_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"7522c309ebedf79ca7b0fb92453610c7a1d438d6","bytes":2708,"sha256":"6b2a1ea0029add48a92fdeabd3638c054d764f45c73b06a4a8cbf938be4afd0c"}},"prior_native32_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"publisher_entry":{"git_blob":"a6a33a6ba4856c721081b0ef417d2da77df5170b","bytes":1870,"sha256":"95faea8f8c7190a854892405660926ece3db1c5e43fc454048647ebb35fe5f64"},"actual_receipt_schema":"P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"initial_stage_checkpoint":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","initial_stage_readback":{"git_blob":"1d0153140c2f8a7ccc81f60b15676940241bacf0","bytes":15621,"sha256":"984e973ecb519f9dbd77d6ab95bf17f194c365ad2e2198bded275ae7baa1cae1"},"actual_activation_parent":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","actual_activation_head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"6eda0093252eecf097bf57c3c485dcf58cb415a4","bytes":5163,"sha256":"d1007d39e8db771e404ed644e61b0b1c896b157c761bc7158863757c5288ec4d"},"returned_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native32/CONTROLLER.py","pin":{"git_blob":"22605bec56631e6ac9ae981ca5787f03f9065f5b","bytes":459619,"sha256":"bef92c3660fafb8df0f489a4fe9dad299fc56f68c5613f0266df60ddf2ce9851"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native32/MANIFEST.json","pin":{"git_blob":"8a511c9a55188572671ac3e2ae59c9829fda797a","bytes":128336,"sha256":"15a981a7d1c1795558c80842b41acb0f2cb37cd37f0a4c72e319e918c10969c9"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native32-once.yml","pin":{"git_blob":"4bdfc1474fecf599e5d8684190ca99d77657bec5","bytes":2733,"sha256":"82ab0918083727b595a7dc61e3c28fb2a01b81b891803c745916d4ae135733e3"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native32/PEER.json","pin":{"git_blob":"b26ea2db439f63155b510e5e55f3c7bd4aa4b3ba","bytes":11969,"sha256":"8f397e7e145015ddc31da57341a371dae0d939b049522acf23799992df09a9e4"}},{"name":"release","path":"research/checkpoints/494839-finite196-native32/ROOT_RELEASE.json","pin":{"git_blob":"6d72c4ad3d1cf3347707560f4184bb85b2757ba8","bytes":9685,"sha256":"756ea72d80bd1205221d101199e90b9ea7cec0929ecb9e593942aef92ef5018d"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP747 and the actual activation parent remain explicitly identified by their exact records. No publication failure, retry or second publisher call is inferred."},"historical_native31_adoption":{"git_blob":"f92ab72f2dd61309cf85d003b27b35e030a903be","bytes":85916,"sha256":"9bd8675d8aad2e203f9b89c0eea53351820cbc986403bac7e1003d5fb04f9b44"},"prior_native32_observer_history":{"first_invalid":{"history":{"git_blob":"92bbc5fbc31c61a4aeae6340f61d66fa9471d7c7","bytes":5827,"sha256":"bfba3cc6e57be10071e104cc6eb59ecfb1bed7ef6e9b468682f83557b21a3b4b"},"result":{"git_blob":"d60fbdae8f7647daece8a63fbfb855b6df520bb5","bytes":86090,"sha256":"e63d7b6ea25bf14385a0309391a272c4f77b4d91d3d0aef13f0b70de6f344e79"},"receipt":{"git_blob":"08f29c5a72ee7ada48af4ccb4478b8ce32e6ee81","bytes":4699,"sha256":"fae0639b979c8c8c546a27f8a0fe4e0e5e358549e389417a89257ee29c460896"},"entry":{"git_blob":"25a7b3daa7ebb3bb0c506cbb7efb9da41dff7b86","bytes":1058,"sha256":"688cf0e70fc2bf8d22aab6b90703de6e78066c6fb26acca427baf643fbf1274e"},"source":{"git_blob":"9765059fb149d54d93085b53953a9e220f4f9d07","bytes":29366,"sha256":"71249c9426b415085c4f33df31a2855707e6445025d38b5bd5f9d741d841cea9"},"peer":{"git_blob":"ef2aa8ea904c579065024b7c80af312fc55f773c","bytes":2612,"sha256":"b6bf689545b51b928d3bd10aff5fd6f222b7b46f8f3bd1c2a50d23b1c0cd29ea"},"comparisons":874,"findings":12,"actual_observer_invocations":1,"complete_results":1,"valid_results":0},"source":{"git_blob":"c77f20f206d58ec4b0afcf35d291cf9618f9b91b","bytes":29366,"sha256":"5a663df8147fbbe9b186dd2347cefa665780779ab06c7d326762a65528c991d1"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"peer":{"git_blob":"1967fbaa27adec61e4fe03bbd23eeedb355b07ff","bytes":2307,"sha256":"8ea6039d4542c49f4836e487e6cb1c855dc5911885ce48273f29901112fa22f6"},"valid_result":{"git_blob":"c2da858fb22bb422193cc0dac94e7bf3d51ddf11","bytes":97055,"sha256":"e933e3437e5529527bdf8a60d2766f4c4d687eab5443dee8e7b88acc14398626"},"valid_receipt":{"git_blob":"88c976100f1711043b91ef99aa58205f5a3cccae","bytes":3566,"sha256":"cc4d81eba1bcc0725956b26688a386be1b1b4fd635c038e4bffbc800702e6457"},"valid_entry":{"git_blob":"b02f8308f123675dbdd2d8efc7951e43a784f068","bytes":1324,"sha256":"4618de5ee9befddce35190b7e3ad66ebef5e7cf274c53927f6dfcd19da965a78"},"custody":{"git_blob":"ed762a6e9404b8f261b0fc78ddcadb9e8b844af0","bytes":3826,"sha256":"551f974e628932119abcc826a8cecf50ff8adcd76c2e89d4bd83aa5043c3ae86"},"origin":{"run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1},"repair_inverse":{"git_blob":"f27e7d606a9dee0e36bde6786f999b03626605a0","bytes":62163,"sha256":"8ac2b3594bdedfd70869f281a682d41418f73490fd5197f221a1533f4511c86b"}},"prior_native33_zero_entry_history":{"closure":{"git_blob":"60f517d0702d89b3757e73c0f30b6de0a76525ae","bytes":9172,"sha256":"cadcbd7e593c50ebd97669d3f23c6929bd8d6bbb0f21ed3d1eebe40611aa787d"},"history":{"schema":"P196_NATIVE33_ROOT_ZERO_SOURCE_ENTRY_HISTORY_V1","status":"CLOSED_PRE_NATIVE_CONTROLLER_FAILURE_NO_AUTHORITY_CHANGE","origin":{"run_id":53244583877,"job_id":164887472710,"head":"c7d813152210987f2211b5e3c85e12461c44b8c2","stage":"cd852e5fc8fb3dc24735437fd6c4732e1b4a9be6","attempt":1,"run_number":1},"publisher":{"entry":{"git_blob":"d4082a75720b39811ca9758313562dc27689fd49","bytes":1963,"sha256":"6573788da4a82f744a5424bc02f91065a4d0a59194a74ec0f148b951f34b297f"},"result":{"git_blob":"02b55a1a2619627ee18a85eefdf25e21a90fa262","bytes":349,"sha256":"c7d753fd2697c17bb79fd15497029f163e26225a6b6424408ca9fc16bf6cc7dc"},"receipt":{"git_blob":"d8f0b5f59c3462a7de1cbc72a1275c89e534f81b","bytes":876,"sha256":"02a451fa5799047adb9517f489f948ed2ded645b325321a9753aad95c7d6d952"}},"original":{"result":{"git_blob":"144a30582ac9a233bc6a6929f7ee90ea210e0ba9","bytes":1107,"sha256":"46d4efa74b3ed3f0e4ca99e9754d2b89c462c00d422e4fc7abef461ebd7128a7"},"inventory":{"git_blob":"7caf0eafdbe8ad88e144961933900b07456536fd","bytes":1214,"sha256":"3f7c030a055c6c93c88e53371e91008b9767f2c351081e2a94496596af05e9f7"},"raw_tree":"3083e5cce2d340a4b13cc888a3d1324d480498e7","log":{"git_blob":"f754f9d236244010623ce4d66cda9cc7bccb69a9","bytes":8848,"sha256":"6f2d6e93e2a37ee6078d243e5f50296ec28f11e65b1ee41cb81601dabf46845d"},"log_entry":{"git_blob":"c4957eed4f3d9e0e51775602ca52a7efb0451d4c","bytes":510,"sha256":"b5aa9ce3d284ca585d473ca9c945dd80c88227e313d8088d4655f1332866d042"},"log_receipt":{"git_blob":"781395a27faf51bef5996460d892031f9fafd6c4","bytes":689,"sha256":"da22aab633a0e4f81283d98ebe94f93309bab2698ba896c20700cc64dab6c051"},"files":[{"path":"ACTIVATE.json","pin":{"git_blob":"2b6695e212a5c2af73f8ceb608a621deaed78236","bytes":1247,"sha256":"63154ef85210b71810d73d0f81fe9be3bafa2ae4428041573fda646c33d7c767"}},{"path":"ACTIVATION_CUSTODY.json","pin":{"git_blob":"c56cad2314940fb1c27ed618dd0f18d8e5c5f9ed","bytes":1306,"sha256":"365b8ef72ac8c695ed1294aa65105e3a756b075ee93194b196b57292ac4a93aa"}},{"path":"CONTROLLER_FAILURE.json","pin":{"git_blob":"45221245c21cdacdc23cac6e577b0dd59d255cee","bytes":1066,"sha256":"0fe4efb2b99a7d8cdb0d4786860a24db416d3872f8819e159e84953bd2efbc2f"}}]},"failure":{"automatic_retry_allowed":false,"consumed_markers":[],"error_type":"RuntimeError","message":"First189 complete provider rows literal plus three exact source/type-qualified object rows","traceback":"Traceback (most recent call last):\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3957, in <module>\n    exit_code = main()\n                ^^^^^^\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3811, in main\n    m, providers = validate_inputs()\n                   ^^^^^^^^^^^^^^^^^\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3513, in validate_inputs\n    require(providers33[\"schema\"] == \"P196_ACTUAL192_QUALIFIED_PROVIDER_TABLE_V1\" and\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 26, in require\n    if not value: raise RuntimeError(message)\n                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^\nRuntimeError: First189 complete provider rows literal plus three exact source/type-qualified object rows\n"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":3,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"95f931e38b8907dd483605fd1ab61492a3323811","bytes":23184,"sha256":"aafa5a79a90ba30b5c2495207a38b3bde597d8cd8dfe4f5a46b94faa90b506dc"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":4,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"763f5d618b19a896d14ce171aba05cf6829102e8","bytes":9698,"sha256":"d6e33daa77c90dd6de5670ac5e51aa78c10abc643a5f8503ec5e65dd681f6f73"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false}],"execution":{"publisher_invocations":1,"controller_workflow_runs":1,"runtime_install_invocations":0,"prior_provider_compiler_invocations":0,"source_compiler_invocations":0,"imported_type_invocations":0,"original_log_requests":1,"actual_observer_invocations":0,"actual_adopter_invocations":0},"unchanged_authority":{"providers":{"git_blob":"7f32f927023d9216a707089157d6717bcbcc5702","bytes":904918,"sha256":"976500d6f7da63d3c8f144ac96589d61c67a0e4fa1b81712c4824d8a73e39fc0"},"current":{"git_blob":"ab0498133771babb3e7d6b86ed26e20ef0a2606b","bytes":57539,"sha256":"065c9754142d6cdcd7cf3b324c0da20706c0b9b66f4419526f50be67c8c4ccf9"},"adoption":{"git_blob":"e191f729c0288be5db6088278b9d73318d67f1d7","bytes":93965,"sha256":"e0ecca6ced092c49fb29bf8fc6513d75a694cc5c2be4b73b4612b8ddac3a50d3"},"ratification":{"git_blob":"0df945e34d692a437cacb3e0ea41e343b8fe9a48","bytes":33099,"sha256":"0e096c2007ba05bbc7a122be06a7402b9b5fabccb241ea134b2c5c032a3009d4"},"object_bytes":103566304,"provider_count":192,"source_identity_count":1125},"new_adoption_created":false,"comparisons":14,"mismatches":0,"checks":[{"name":"actual original run and head","ok":true},{"name":"actual three-member inventory","ok":true},{"name":"whole exact original files","ok":true},{"name":"raw tree exactly original inventory","ok":true},{"name":"activation full value preserved under canonical serialization","ok":true},{"name":"original consumed markers empty","ok":true},{"name":"failure exact validation branch","ok":true},{"name":"validation before runtime, object restore and source loop","ok":true},{"name":"all fixed five source identities remain outside consumed1125","ok":true},{"name":"actual original-log request once","ok":true},{"name":"actual publisher once","ok":true},{"name":"existing authority exact unchanged","ok":true},{"name":"actual outer key differs from failed controller","ok":true},{"name":"no restored binary or source output in actual preserved inventory","ok":true}],"repair_obligation":"Correct only the erroneous outer prior185 key to actual prior189 in a fresh controller route; preserve nested historical prior185. The five untouched source bytes remain eligible for their first actual source entries. Native33 is closed and must never be replayed.","mathematical_status":"No new Lean result. Original196 and unrestricted original all-N DFA remain open."}},"actual_metadata_prefix":"research/checkpoints/494839-finite196-native34/evidence/","current_native34_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"8629cc8059ed8a2587245a80100f75c7d5240130","bytes":875,"sha256":"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a"},"publisher_entry":{"git_blob":"6fca13cb5433571fcfefd6edcc31e456fc851d36","bytes":988,"sha256":"1ad717d8ae40c48f8c9e360b96e91abc7bf3b7e20c19f693822a9d61f0c1d839"},"actual_receipt_schema":"P196_NATIVE34_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"path":[]},"publication_result_reference":{"record":{"git_blob":"8629cc8059ed8a2587245a80100f75c7d5240130","bytes":875,"sha256":"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a"},"path":["result"]},"initial_stage_checkpoint":"fb8455d7c41cab45537f9f031881cf66c4e1accc","initial_stage_readback":{"git_blob":"c1cac16bc79c10aeba33aeef2674b29bd13a62be","bytes":18105,"sha256":"c7d5a2beb548fc00f884491f3dfa26f5c53806989e6471bed7036be3f24be0b1"},"actual_activation_parent":"086d7eb2d3838f3eadda07e191a174e11d95ced2","actual_activation_head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"5b54da48c35331876f808941b5f231bb3432771c","bytes":5163,"sha256":"2a16b0a61bea5cab9ede659a41e7f35fbb7340f913db0a41dffe82e9df9f89cf"},"returned_result":{"record":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"path":[]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native34/CONTROLLER.py","pin":{"git_blob":"1e533506d333e09948666d9e3d199bd854fd41f0","bytes":536747,"sha256":"3625df53b9c3dbf8cab085f56e2382c67c2a8efa8bee689f3186c4a757086fce"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native34/MANIFEST.json","pin":{"git_blob":"5d9e5b5ca31474473e1a1d3a9e80b4b496be3c10","bytes":136737,"sha256":"c9f2c9d70012b5b24fb6ebc58d9ce2fce99f133efcd44db074aa2f76cba1b4a6"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native34-once.yml","pin":{"git_blob":"0458ea6dd30b754c68e7cf8859b20532139dc551","bytes":2733,"sha256":"4f2ec74cd9a753c9a9970439e8cb8884a5bffbeeb08f1be720010b0ed897c272"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native34/PEER.json","pin":{"git_blob":"5ca340b74961c52ab8b4418876292a70a8d29175","bytes":4422,"sha256":"e8bd87aeff2489be368b3d94f00b249dd794be4cabd6f2b33ef8faef0879e2cd"}},{"name":"release","path":"research/checkpoints/494839-finite196-native34/ROOT_RELEASE.json","pin":{"git_blob":"bbfccc954bee12e430ad0c1535fa01aff23b0539","bytes":2999,"sha256":"12cece195f53b780f0185fe403d767dd1f6ae8c313d9beede4afd467c82166e0"}}],"activation_absent_required":true,"raw_parent_check_rows_retained":false},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publication receipt records one publisher invocation and one successful activation. Its result is a separately saved immutable record, joined by the full pin in receipt.result. That full result preserves actual parent, head, activation and six completed checks. The exact reviewed publisher requires five immutable canonical files, flat release bindings and absent ACTIVATE at the actual parent before a non-forced compare-and-swap. All five files are also present in the whole initial staged checkpoint readback. The initial staging commit and the later actual activation parent are retained as distinct exact identities; the successful publisher performed the same five complete immutable-file checks and the absent-activation check at its actual parent. This receipt does not retain individual parent-check rows; none are fabricated. No failure, retry or second publisher call is inferred."}};
function verifyRetainedNative34History(input){
  const B=NATIVE34_ADOPTION_BINDINGS;
  const require=(ok,label)=>{if(!ok)throw Error("Native34 adoption input: "+label);};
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
  require(input&&input.schema==="P196_FINITE196_NATIVE34_ADOPTION_BUILDER_INPUT_V1","exact input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete documents");
  const plan=read(D.plan,"plan",B.plan);
  const prior=read(D.prior_providers,"prior192",B.prior_providers);
  const ledger=read(D.prior_consumption,"prior1125",B.prior_consumption);
  const priorAdoption=read(D.prior_adoption,"prior Native32 complete adoption",B.prior_adoption);
  const obs=read(D.observation,"Root actual observation",B.actual_evidence.observation);
  const observedInput=read(D.observer_input,"Root actual observer input",B.actual_evidence.observer_input);
  const rawReadback=read(D.member_readback,"complete current-member readback",B.actual_evidence.member_readback);
  const rb={...rawReadback,members:rawReadback.checks.map(r=>({...r,matched:r.whole_member_hash_verified})),file_count:rawReadback.files,physical_checkpoint:rawReadback.checkpoint_commit};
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
  exact([B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.original_job_log_requests],[1,1,1],"separately Root-bound current Native34 invocation accounting");
  exact(priorAdoption.prior_native17_observer_execution,B.prior_native17_observer_execution,"prior Native17 exact adopted invocation accounting");
  exact([B.prior_native17_observer_execution.actual_observer_invocations,B.prior_native17_observer_execution.complete_results,B.prior_native17_observer_execution.original_job_log_requests],[1,1,1],"prior Native17 one awaited observation and one retained result");
  exact(priorAdoption.prior_native16_observer_error_history,B.prior_native16_observer_history.error_history,"prior adoption retains exact Native16 host-error history");
  exact(priorAdoption.prior_native16_ratification,B.prior_native16_observer_history.ratification,"prior adoption retains exact Native16 ratification");
  exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native32 adoption");
  exact(plan.prior_actual_authority.ratification,B.prior_native32_ratification,"plan immediate Native32 ratification");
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
  const historical30Adoption=read(D.historical_native30_adoption,"historical Native30 complete adoption",B.historical_native30_adoption);
  exact(historical30Adoption.observer_execution,B.prior_native30_observer_execution,"prior Native30 exact adopted observer execution");
  exact([B.prior_native30_observer_execution.actual_observer_invocations,B.prior_native30_observer_execution.complete_results,B.prior_native30_observer_execution.original_job_log_requests],[1,1,1],"prior Native30 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native30_data_adopter_history,B.prior_native30_data_adopter_history,"complete prior Native30 data-adopter history");
  exact(plan.prior_actual_authority.native30_publication_history,B.prior_native30_publication_history,"complete prior Native30 publication history");
  exact([historical30Adoption.source_and_type_admissions.length,historical30Adoption.consumed.length,historical30Adoption.rejected_sources.length,historical30Adoption.uninvoked.length],[5,6,1,0],"prior Native30 complete mixed partition");
  exact(historical30Adoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"prior Native30 complete dispositions");
  exact(historical30Adoption.source_and_type_admissions.map(r=>r.source.git_blob),["c9e0fc4ebdbdf7fc4151ad824d373e84aa0622b5","dad09b674cc4c9ebd9b60251b871879f899015b6","ce0747f45823585b762f66f67fe0fa60e849d3e5","d0ff1b610fded5c099c84026e7e4308395bed775","22a61e6246bb12d80434616df19055771565dbe8"],"prior Native30 exact five admitted identities");
  exact(historical30Adoption.rejected_sources.map(r=>r.source.git_blob),["adc8de67a078a124321c3095df77c30deb9b2f35"],"prior Native30 exact rejected RightAlias identity");
  exact(historical30Adoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false]],"prior Native30 rejection consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(historical30Adoption[k],[],"prior Native30 explicit empty scope "+k);
  const historical30Ratification=read(D.historical_native30_ratification,"prior Native30 actual ratification",B.prior_native30_ratification);
  exact([historical30Ratification.schema,historical30Ratification.status],["P196_NATIVE30_ROOT_ACTUAL_RATIFICATION_V1","ROOT_ADOPTED_EXACT_NATIVE30_SOURCE_AND_IMPORTED_TYPES"],"prior Native30 exact ratification schema");
  exact([historical30Ratification.providers,historical30Ratification.current,historical30Ratification.adoption],[plan.baseline.actual185,plan.baseline.current1114,B.historical_native30_adoption],"actual185/current1114 historical authority");
  exact(historical30Ratification.prior,{providers:plan.baseline.actual180,current:plan.baseline.current1108,adoption:B.historical_native29_adoption,ratification:B.prior_native29_ratification},"prior Native30 retains exact Native29 authority");
  exact([historical30Ratification.execution.actual_observer_invocations,historical30Ratification.execution.complete_observer_results,historical30Ratification.execution.original_log_requests,historical30Ratification.execution.actual_adopter_invocations,historical30Ratification.execution.complete_adopter_results,historical30Ratification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native30 exact original and data execution");
  exact([historical30Ratification.execution.actual_native_activations,historical30Ratification.execution.publisher_invocations,historical30Ratification.execution.prior_provider_or_type_replays,historical30Ratification.execution.old_original_endpoint_requests],[1,2,0,0],"prior Native30 original publication2 native1 without replay");
  exact(historical30Ratification.current_publication_history,B.prior_native30_publication_history,"prior Native30 complete two-call publication history");
  exact(historical30Ratification.adopter_actual_receipt,B.prior_native30_data_adopter_history.receipt,"exact prior Native30 actual data receipt");
  const historical30DataReceipt=read(D.historical_native30_data_adopter_receipt,"prior Native30 actual data receipt",B.prior_native30_data_adopter_history.receipt);
  exact([historical30DataReceipt.schema,historical30DataReceipt.status],["P196_FINITE196_NATIVE30_ACTUAL_DATA_ADOPTER_RECEIPT_V1","ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED"],"prior Native30 exact data receipt schema");
  exact(historical30DataReceipt.documents,{adoption:B.historical_native30_adoption,current:plan.baseline.current1114,providers:plan.baseline.actual185},"prior Native30 actual output document pins");
  exact([historical30DataReceipt.actual_adopter_invocations,historical30DataReceipt.complete_adopter_results,historical30DataReceipt.distinct_adopter_results],[1,1,1],"prior Native30 data evaluations1 completions1 distinct1");
  exact([historical30DataReceipt.original_log_requests,historical30DataReceipt.actual_observer_invocations,historical30DataReceipt.complete_observer_results,historical30DataReceipt.actual_native_activations,historical30DataReceipt.publisher_invocations],[1,1,1,1,2],"prior Native30 actual publication and observation");
  exact([historical30DataReceipt.prior_provider_or_type_replays,historical30DataReceipt.old_original_endpoint_requests],[0,0],"prior Native30 no prior proof or original replay");
  for(const k of ["prior_native29_observer_execution","prior_native29_ratification","prior_native29_data_adopter_history","prior_native29_publication_history","prior_native28_observer_execution","prior_native28_ratification","prior_native28_data_adopter_history","prior_native28_publication_history","prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native26_observer_execution","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native24_data_adopter_history","prior_native25_zero_entry_history"])exact(historical30Adoption[k],B[k],"prior Native30 retained history "+k);
  exact([historical30Adoption.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0),historical30Adoption.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],[13,13],"prior Native30 complete type and audit counts");
  const historical31Adoption=read(D.historical_native31_adoption,"historical Native31 complete adoption",B.historical_native31_adoption);
  exact(historical31Adoption.observer_execution,B.prior_native31_observer_execution,"prior Native31 exact adopted observer execution");
  exact([B.prior_native31_observer_execution.actual_observer_invocations,B.prior_native31_observer_execution.complete_results,B.prior_native31_observer_execution.original_job_log_requests],[1,1,1],"prior Native31 observer1 complete1 log1");
  exact(plan.prior_actual_authority.native31_data_adopter_history,B.prior_native31_data_adopter_history,"complete prior Native31 data-adopter history");
  exact(plan.prior_actual_authority.native31_publication_history,B.prior_native31_publication_history,"complete prior Native31 publication history");
  exact([historical31Adoption.source_and_type_admissions.length,historical31Adoption.consumed.length,historical31Adoption.rejected_sources.length,historical31Adoption.uninvoked.length],[4,5,1,0],"prior Native31 complete mixed partition");
  exact(historical31Adoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"prior Native31 complete dispositions");
  exact(historical31Adoption.source_and_type_admissions.map(r=>r.source.git_blob),["345fdeef89022b9b9f6c8141174dc69e4f588a4e","6e1f251099c0c0995ebcdd019a7e41d1843c4a54","2f8059b806e531fd521caecadbe0d97be82f38eb","a989be679ffc483ba4bd92392122899477fbfe81"],"prior Native31 exact four admitted identities");
  exact(historical31Adoption.rejected_sources.map(r=>r.source.git_blob),["f8b116e673f545dfb015113d7d948df23632b17c"],"prior Native31 exact rejected Contraction identity");
  exact(historical31Adoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false]],"prior Native31 rejection consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(historical31Adoption[k],[],"prior Native31 explicit empty scope "+k);
  const historical31Ratification=read(D.historical_native31_ratification,"prior Native31 actual ratification",B.prior_native31_ratification);
  exact([historical31Ratification.schema,historical31Ratification.status],["P196_NATIVE31_ROOT_ACTUAL_RATIFICATION_V1","ROOT_ADOPTED_EXACT_NATIVE31_SOURCE_AND_IMPORTED_TYPES"],"prior Native31 exact ratification schema");
  exact([historical31Ratification.providers,historical31Ratification.current,historical31Ratification.adoption],[plan.baseline.actual189,plan.baseline.current1119,B.historical_native31_adoption],"actual189/current1119 historical authority");
  exact(historical31Ratification.prior,{providers:plan.baseline.actual185,current:plan.baseline.current1114,adoption:B.historical_native30_adoption,ratification:B.prior_native30_ratification},"prior Native31 retains exact Native30 authority");
  exact([historical31Ratification.execution.actual_observer_invocations,historical31Ratification.execution.complete_observer_results,historical31Ratification.execution.original_log_requests,historical31Ratification.execution.actual_adopter_invocations,historical31Ratification.execution.complete_adopter_results,historical31Ratification.execution.distinct_adopter_results],[1,1,1,1,1,1],"prior Native31 exact original and data execution");
  exact([historical31Ratification.execution.actual_native_activations,historical31Ratification.execution.publisher_invocations,historical31Ratification.execution.prior_provider_or_type_replays,historical31Ratification.execution.old_original_endpoint_requests],[1,1,0,0],"prior Native31 original publication1 native1 without replay");
  exact(historical31Ratification.current_publication_history,B.prior_native31_publication_history,"prior Native31 complete one-call publication history");
  exact(historical31Ratification.adopter_actual_receipt,B.prior_native31_data_adopter_history.receipt,"exact prior Native31 actual data receipt");
  const historical31DataReceipt=read(D.historical_native31_data_adopter_receipt,"prior Native31 actual data receipt",B.prior_native31_data_adopter_history.receipt);
  exact([historical31DataReceipt.schema,historical31DataReceipt.status],["P196_FINITE196_NATIVE31_ACTUAL_DATA_ADOPTER_RECEIPT_V1","ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED"],"prior Native31 exact data receipt schema");
  exact(historical31DataReceipt.documents,{adoption:B.historical_native31_adoption,current:plan.baseline.current1119,providers:plan.baseline.actual189},"prior Native31 actual output document pins");
  exact([historical31DataReceipt.actual_adopter_invocations,historical31DataReceipt.complete_adopter_results,historical31DataReceipt.distinct_adopter_results],[1,1,1],"prior Native31 data evaluations1 completions1 distinct1");
  exact([historical31DataReceipt.original_log_requests,historical31DataReceipt.actual_observer_invocations,historical31DataReceipt.complete_observer_results,historical31DataReceipt.actual_native_activations,historical31DataReceipt.publisher_invocations],[1,1,1,1,1],"prior Native31 actual publication and observation");
  exact([historical31DataReceipt.prior_provider_or_type_replays,historical31DataReceipt.old_original_endpoint_requests],[0,0],"prior Native31 no prior proof or original replay");
  for(const k of ["prior_native30_observer_execution","prior_native30_ratification","prior_native30_data_adopter_history","prior_native30_publication_history","prior_native29_observer_execution","prior_native29_ratification","prior_native29_data_adopter_history","prior_native29_publication_history","prior_native28_observer_execution","prior_native28_ratification","prior_native28_data_adopter_history","prior_native28_publication_history","prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native26_observer_execution","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native24_data_adopter_history","prior_native25_zero_entry_history"])exact(historical31Adoption[k],B[k],"prior Native31 retained history "+k);
  exact([historical31Adoption.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0),historical31Adoption.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],[5,4],"prior Native31 complete type and audit counts");
  exact(priorAdoption.observer_execution,B.prior_native32_observer_execution,"prior Native32 exact adopted observer execution");
  exact([B.prior_native32_observer_execution.actual_observer_invocations,B.prior_native32_observer_execution.complete_results,B.prior_native32_observer_execution.valid_results,B.prior_native32_observer_execution.original_job_log_requests],[2,2,1,1],"prior Native32 observer two complete one valid and one original log");
  exact(plan.prior_actual_authority.native32_observer_execution,B.prior_native32_observer_execution,"complete prior Native32 observer history");
  exact(plan.prior_actual_authority.native32_data_adopter_history,B.prior_native32_data_adopter_history,"complete prior Native32 data-adopter history");
  exact(plan.prior_actual_authority.native32_publication_history,B.prior_native32_publication_history,"complete prior Native32 publication history");
  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[3,6,3,0],"prior Native32 complete mixed partition");
  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"prior Native32 complete dispositions");
  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["a2351caf75daa5a1c986e78f8beed47591ae56eb","d35e0acdede94f6e765a242d875cf0c4780a735b","7b09e6de0c1345e2875261e4153e08d626ede6e2"],"prior Native32 three admitted source identities");
  exact(priorAdoption.rejected_sources.map(r=>r.source.git_blob),["df58877147d6e6ff1d0aa1dd26eee09a1e1bcadd","262e7c095cf8ea49d41131874f732b906f0b9639","efa57d07e51a767073718f1ce1874c79e6cf1453"],"prior Native32 three rejected identities");
  exact(priorAdoption.rejected_sources.map(r=>[r.consumed,r.admitted]),[[true,false],[true,false],[true,false]],"prior Native32 rejections consumed without admission");
  for(const k of ["uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native32 explicit empty scope "+k);
  exact([priorAdoption.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0),priorAdoption.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],[8,8],"prior Native32 complete type and audit counts");
  const priorRatification=read(D.prior_ratification,"prior Native32 actual ratification",B.prior_native32_ratification);
  exact([priorRatification.schema,priorRatification.status],["P196_NATIVE32_ROOT_ACTUAL_RATIFICATION_V1","ROOT_ADOPTED_EXACT_NATIVE32_SOURCE_AND_IMPORTED_TYPES"],"prior Native32 exact ratification schema");
  exact([priorRatification.providers,priorRatification.current,priorRatification.adoption],[B.prior_providers,B.prior_consumption,B.prior_adoption],"actual192/current1125 immediate authority");
  exact(priorRatification.prior,{providers:plan.baseline.actual189,current:plan.baseline.current1119,adoption:B.historical_native31_adoption,ratification:B.prior_native31_ratification},"prior Native32 retains exact Native31 authority");
  exact([priorRatification.execution.actual_observer_invocations,priorRatification.execution.complete_observer_results,priorRatification.execution.valid_observer_results,priorRatification.execution.original_log_requests,priorRatification.execution.actual_adopter_invocations,priorRatification.execution.complete_adopter_results,priorRatification.execution.distinct_adopter_results],[2,2,1,1,1,1,1],"prior Native32 truthful original observer and data execution");
  exact([priorRatification.execution.actual_native_activations,priorRatification.execution.publisher_invocations,priorRatification.execution.prior_provider_or_type_replays,priorRatification.execution.old_original_endpoint_requests],[1,1,0,0],"prior Native32 original publication1 native1 without replay");
  exact(priorRatification.current_publication_history,B.prior_native32_publication_history,"prior Native32 complete publication history");
  exact(priorRatification.adopter_actual_receipt,B.prior_native32_data_adopter_history.receipt,"exact prior Native32 actual data receipt");
  const priorDataReceipt=read(D.prior_data_adopter_receipt,"prior Native32 actual data receipt",B.prior_native32_data_adopter_history.receipt);
  exact([priorDataReceipt.schema,priorDataReceipt.status],["P196_NATIVE32_ACTUAL_DATA_ADOPTER_RECEIPT_V1","ROOT_DATA_ADOPTION_COMPLETED_RATIFICATION_PENDING"],"prior Native32 immutable pre-ratification data receipt");
  exact(priorDataReceipt.documents,{adoption:B.prior_adoption,current:B.prior_consumption,providers:B.prior_providers},"prior Native32 actual output document pins");
  exact([priorDataReceipt.actual_adopter_invocations,priorDataReceipt.complete_adopter_results,priorDataReceipt.distinct_adopter_results],[1,1,1],"prior Native32 data evaluations1 completions1 distinct1");
  exact(priorDataReceipt.original_native_source_type_log_replays,0,"prior Native32 no original replay");
  exact([priorDataReceipt.observer_history.invocations,priorDataReceipt.observer_history.completions,priorDataReceipt.observer_history.valid],[2,2,1],"prior data receipt retains invalid plus valid observer history");
  for(const k of ["prior_native31_observer_execution","prior_native31_ratification","prior_native31_data_adopter_history","prior_native31_publication_history","prior_native30_observer_execution","prior_native30_ratification","prior_native30_data_adopter_history","prior_native30_publication_history","prior_native29_observer_execution","prior_native29_ratification","prior_native29_data_adopter_history","prior_native29_publication_history","prior_native28_observer_execution","prior_native28_ratification","prior_native28_data_adopter_history","prior_native28_publication_history","prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native26_observer_execution","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native24_data_adopter_history","prior_native25_zero_entry_history"])exact(priorAdoption[k],B[k],"prior Native32 retained history "+k);
  const historical31Providers=read(D.historical_native31_providers,"whole historical actual189",plan.baseline.actual189);
  const historical31Ledger=read(D.historical_native31_consumption,"whole historical current1119",plan.baseline.current1119);
  exact(prior.providers.slice(0,189),historical31Providers.providers,"all first189 full provider rows retained literally in actual192");
  exact(prior.providers.slice(189),priorAdoption.source_and_type_admissions,"only three exact actual32 source/type admissions appended");
  exact(prior.binary_full_readback,{prior189:historical31Providers.binary_full_readback,native32:priorAdoption.binary_full_readback},"genuine outer prior189 custody key and exact nested historical readback");
  exact(ledger.excluded_source_ids,[...new Set([...historical31Ledger.excluded_source_ids,...priorAdoption.consumed.map(r=>r.source.git_blob)])].sort(),"exact prior1125 union from1119 plus six actual32 consumed identities");
  const H32=B.prior_native32_observer_history;
  const historical32Observation=read(D.historical_native32_observation,"complete prior Native32 valid observation",H32.valid_result);
  const historical32Input=read(D.historical_native32_observer_input,"complete prior Native32 original observer input",H32.input);
  const historical32Receipt=read(D.historical_native32_observer_receipt,"complete prior Native32 fresh valid receipt",H32.valid_receipt);
  const historical32Entry=read(D.historical_native32_observer_entry,"complete prior Native32 fresh valid entry",H32.valid_entry);
  exact([historical32Observation.status,historical32Observation.comparisons,historical32Observation.findings,historical32Observation.admitted_source_count,historical32Observation.admitted_full_types,historical32Observation.admitted_ordered_audits],["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",909,[],3,8,8],"prior Native32 complete valid result");
  for(const [name,pin] of Object.entries(historical32Observation.documents))read(historical32Input.documents[name],"prior Native32 exact observed original "+name,pin);
  exact([historical32Observation.plan,historical32Observation.run_id,historical32Observation.job_id,historical32Observation.head],[H32.plan,H32.origin.run_id,H32.origin.job_id,H32.origin.head],"prior Native32 exact original observer origin");
  exact(historical32Receipt.schema,"P196_NATIVE32_REPAIRED_ACTUAL_OBSERVER_RECEIPT_V1","prior actual repaired observer receipt schema");
  exact([historical32Receipt.source,historical32Receipt.plan,historical32Receipt.peer,historical32Receipt.input,historical32Receipt.result,historical32Receipt.custody],[H32.source,H32.plan,H32.peer,H32.input,H32.valid_result,H32.custody],"prior complete repaired observer receipt custody");
  exact([historical32Receipt.actual_observer_invocations,historical32Receipt.complete_results,historical32Receipt.valid_results,historical32Receipt.source_specific_invocations,historical32Receipt.source_specific_complete_results,historical32Receipt.original_job_log_requests],[2,2,1,1,1,1],"prior observer two complete one valid and fresh source once");
  exact(historical32Receipt.original_source_type_provider_log_replays,0,"prior fresh observer causes no original replay");
  exact([historical32Receipt.comparisons,historical32Receipt.findings,historical32Receipt.status],[historical32Observation.comparisons,[],historical32Observation.status],"prior valid actual receipt complete result");
  exact(historical32Receipt.candidates,historical32Observation.admitted_candidates.map(c=>({module:c.module,source:c.source,object:c.object})),"prior exact candidate receipt projection");
  exact([historical32Receipt.candidates.length,historical32Receipt.admitted_full_types,historical32Receipt.admitted_ordered_audits],[3,8,8],"prior exact source/type/audit totals");
  exact(historical32Receipt.entry,H32.valid_entry,"prior exact repaired observer entry");
  exact([historical32Entry.schema,historical32Entry.source,historical32Entry.plan,historical32Entry.peer,historical32Entry.input],["P196_NATIVE32_REPAIRED_ACTUAL_OBSERVER_ENTRY_V1",H32.source,H32.plan,H32.peer,H32.input],"prior repaired observer entry exact subjects");
  exact([historical32Entry.source_specific_invocation,historical32Entry.total_observer_invocation,historical32Entry.automatic_retry_allowed,historical32Entry.original_source_type_provider_log_replays],[1,2,false,0],"prior repaired source once and exact total execution without automatic replay");
  const firstInvalid=H32.first_invalid;
  const invalidHistory=read(D.historical_native32_invalid_history,"complete first invalid observer history",firstInvalid.history);
  const invalidReceipt=read(D.historical_native32_invalid_receipt,"first invalid actual observer receipt",firstInvalid.receipt);
  const invalidObservation=read(D.historical_native32_invalid_observation,"first invalid complete observation",firstInvalid.result);
  const invalidEntry=read(D.historical_native32_invalid_entry,"first invalid actual observer entry",firstInvalid.entry);
  exact([historical32Receipt.first_invalid_history,historical32Receipt.first_invalid_receipt,historical32Entry.first_invalid_history,historical32Entry.first_invalid_receipt],[D.historical_native32_invalid_history.pin,D.historical_native32_invalid_receipt.pin,D.historical_native32_invalid_history.pin,D.historical_native32_invalid_receipt.pin],"fresh observer and receipt explicitly retain first invalid execution");
  exact([invalidHistory.schema,invalidHistory.status],["P196_NATIVE32_FIRST_INVALID_OBSERVER_HISTORY_V1","FIRST_ORIGINAL_OBSERVATION_COMPLETE_INVALID_EVIDENCE_NO_ADMISSIONS"],"complete first invalid history schema");
  exact([invalidHistory.source,invalidHistory.plan,invalidHistory.input,invalidHistory.entry,invalidHistory.receipt,invalidHistory.result,invalidHistory.source_peer],[firstInvalid.source,H32.plan,H32.input,firstInvalid.entry,firstInvalid.receipt,firstInvalid.result,firstInvalid.peer],"first invalid history exact immutable subjects with same plan and input");
  exact(invalidHistory.execution,{actual_observer_invocations:1,complete_results:1,valid_results:0,original_job_log_requests:1,adopter_invocations:0,source_or_type_or_provider_replays:0},"first invalid execution truthfully retained");
  exact([invalidReceipt.schema,invalidReceipt.status,invalidReceipt.actual_observer_invocations,invalidReceipt.complete_results,invalidReceipt.original_job_log_requests],["P196_NATIVE32_ACTUAL_OBSERVER_RECEIPT_V1","INVALID_EVIDENCE",1,1,1],"first complete invalid receipt exact execution");
  exact([invalidReceipt.source,invalidReceipt.plan,invalidReceipt.input,invalidReceipt.entry,invalidReceipt.peer,invalidReceipt.custody,invalidReceipt.result],[firstInvalid.source,H32.plan,H32.input,firstInvalid.entry,firstInvalid.peer,H32.custody,firstInvalid.result],"same immutable original evidence retained for first invalid observation");
  exact([invalidEntry.schema,invalidEntry.source,invalidEntry.plan,invalidEntry.input,invalidEntry.peer,invalidEntry.custody,invalidEntry.invocation,invalidEntry.automatic_retry_allowed],["P196_NATIVE32_ACTUAL_OBSERVER_ENTRY_V1",firstInvalid.source,H32.plan,H32.input,firstInvalid.peer,H32.custody,1,false],"first actual entry unchanged");
  exact([invalidObservation.status,invalidObservation.comparisons,invalidObservation.checks.length,invalidObservation.findings.length,invalidObservation.admitted_source_count,invalidObservation.admitted_full_types,invalidObservation.admitted_ordered_audits],["INVALID_EVIDENCE",874,874,12,0,0,0],"first invalid complete result grants zero admission");
  exact(invalidObservation.admitted_candidates,[],"first invalid result cannot supply candidates");
  exact([invalidObservation.plan,invalidObservation.documents,invalidObservation.run_id,invalidObservation.job_id,invalidObservation.head],[H32.plan,historical32Observation.documents,H32.origin.run_id,H32.origin.job_id,H32.origin.head],"first and valid observations bind the same original bytes and origin");
  const invalidNames=[];for(let i=0;i<6;i++)invalidNames.push("source command "+i+" same exact runtime path");for(const i of [1,3,4])invalidNames.push("type command "+i+" same exact runtime path","type receipt command "+i+" same exact runtime path");
  exact(invalidObservation.findings.map(r=>r.check).sort(),invalidNames.sort(),"exact twelve first invalid runtime-path findings");
  exact(invalidObservation.checks.filter(r=>!r.pass).map(r=>r.name).sort(),invalidNames.slice().sort(),"no other first invalid check class");
  exact([invalidReceipt.findings,invalidHistory.findings],[invalidObservation.findings,invalidObservation.findings],"complete initial findings retained without rewriting");
  const observerInverse=read(D.historical_native32_observer_repair_inverse,"whole one-literal observer repair inverse",H32.repair_inverse);
  exact([observerInverse.before,observerInverse.after],[firstInvalid.source,H32.source],"whole repair inverse binds exact old and fresh observer");
  exact([textPin(observerInverse.before_utf8),textPin(observerInverse.after_utf8)],[firstInvalid.source,H32.source],"complete old and new observer bytes");
  const oldRuntime='const suffix="/native321-runtime-"+run.id+"/lean-4.19.0-linux/bin/lean";',newRuntime='const suffix="/native311-runtime-"+run.id+"/lean-4.19.0-linux/bin/lean";';
  exact(observerInverse.before_utf8.split(oldRuntime).length-1,1,"unique exact old numeric runtime literal");
  exact(observerInverse.after_utf8,observerInverse.before_utf8.replace(oldRuntime,newRuntime),"one exact numeric runtime literal only; all other gates literal");
  exact(observerInverse.before_utf8,observerInverse.after_utf8.replace(newRuntime,oldRuntime),"complete inverse restores exact first observer");
  exact([invalidHistory.correction.source,invalidHistory.correction.inverse,invalidHistory.correction.whole_plan_unchanged,invalidHistory.correction.whole_input_unchanged],[H32.source,H32.repair_inverse,H32.plan,H32.input],"history records exact fresh source with unchanged whole plan and input");
  exact([historical32Observation.actual_native_or_provider_execution_by_observer,historical32Observation.old_original_endpoint_requests],[0,0],"exact reviewed pure-observer result records no execution or endpoint replay");
  exact([priorAdoption.current_native32_observer_first_invalid,priorAdoption.current_native32_observer_repair_inverse],[H32.first_invalid,H32.repair_inverse],"prior adopted first invalid result and exact repair remain complete");
  exact([priorDataReceipt.observer_history.first_invalid,priorDataReceipt.observer_history.valid_result],[H32.first_invalid.result,H32.valid_result],"prior adopted invalid and valid result pins remain distinct");
  const zero33=read(D.prior_native33_zero_entry,"closed Native33 pre-native zero-entry history",B.prior_native33_zero_entry_history.closure);
  exact(zero33,B.prior_native33_zero_entry_history.history,"whole Native33 zero-entry history remains literal");
  exact(plan.prior_actual_authority.native33_zero_entry_history,B.prior_native33_zero_entry_history,"separate Native33 zero-entry plan history");
  exact([zero33.schema,zero33.status,zero33.comparisons,zero33.mismatches],["P196_NATIVE33_ROOT_ZERO_SOURCE_ENTRY_HISTORY_V1","CLOSED_PRE_NATIVE_CONTROLLER_FAILURE_NO_AUTHORITY_CHANGE",14,0],"closed Root Native33 validation failure");
  exact(zero33.failure.consumed_markers,[],"no Native33 source identity consumed");
  exact(zero33.unchanged_authority,{providers:B.prior_providers,current:B.prior_consumption,adoption:B.prior_adoption,ratification:B.prior_native32_ratification,object_bytes:103566304,provider_count:192,source_identity_count:1125},"Native33 leaves actual192/current1125 authority unchanged");
  exact([zero33.execution.publisher_invocations,zero33.execution.controller_workflow_runs,zero33.execution.runtime_install_invocations,zero33.execution.prior_provider_compiler_invocations,zero33.execution.source_compiler_invocations,zero33.execution.imported_type_invocations,zero33.execution.original_log_requests,zero33.execution.actual_observer_invocations,zero33.execution.actual_adopter_invocations],[1,1,0,0,0,0,1,0,0],"truthful Native33 publication and zero compilation/observation/adoption");
  exact(zero33.new_adoption_created,false,"no invented Native33 adoption");
  exact(zero33.source_dispositions.map(r=>[r.index,r.module,r.source]),plan.targets.map(r=>[r.index,r.module,r.source]),"same five untouched Native33 identities selected for fresh34");
  for(const s of zero33.source_dispositions){exact([s.consumed,s.source_compiler_invocations,s.imported_type_invocations],[false,0,0],"explicit Native33 untouched identity "+s.index);require(!ledger.excluded_source_ids.includes(s.source.git_blob),"no Native33 identity added to current1125");}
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
  return true;
}

const NATIVE37_ADOPTION_BINDINGS={"schema":"P196_FINITE196_NATIVE37_ADOPTION_BINDINGS_V1","plan":{"git_blob":"1f6931afcef999259673b22c86cabd352825a3d0","bytes":545016,"sha256":"bcb2ad5b18ed5592b518e2605e75ea6998d04a287e529bda0644866134975261"},"observer":{"git_blob":"551e0afd1d7e889ff5d9fdac8388546198044401","bytes":29366,"sha256":"5ab72c70a467b63c143cd83a3af66114a2773cd972484d1ae8167adbc68427d0"},"observer_schema":{"git_blob":"c24b89a9b46540c51db78c1d84bff9b451a0648d","bytes":7248,"sha256":"e71902f59ce606cbebdd49b27d2917ce93e14f55c0420c23e25e0ec3769ffea0"},"observer_peer":{"git_blob":"7381b1eb0b10a161f9cbb78e190f9e1293b6c89d","bytes":2123,"sha256":"d4d4f3193b547d6590522a8bd00d77609b75d2bacfd46b1999c9234d1272ee00"},"prior_providers":{"git_blob":"c440817a18a48edc104b80ad1e46a1a5bb7876d4","bytes":922424,"sha256":"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726"},"prior_consumption":{"git_blob":"8d49f36a94befa61ec1b9ee963a1f650aff904fb","bytes":57393,"sha256":"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b"},"prior_adoption":{"git_blob":"8165ae6057d58b97b9396f20ee3917bb332d1dcc","bytes":106731,"sha256":"b9e779448ed44ba629f2a54e85ac6828eba22bf1a7505d6167086f75f4b275ca"},"origin":{"run_id":53257872869,"job_id":164929822729,"head":"6eb629de7f4bba90658a8d8b06033bddc0bcf978","stage":"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed","attempt":1,"run_number":1},"expected_counts":{"copied_providers":195,"copied_object_bytes":105690600,"new_sources":9,"source_bytes":173535,"drivers":9,"driver_bytes":17402,"public_types":28,"ordered_audits":28},"parent_schemas":{"providers":"P196_ACTUAL195_QUALIFIED_PROVIDER_TABLE_V1","current":"P196_CURRENT_ORIGINAL1130_CONSUMPTION_V1","adoption":"P196_FINITE196_NATIVE34_ROOT_ADOPTION_V1"},"historical_native11_pre_entry":{"closure":{"git_blob":"b2c7ec06304b93204cb5f67e1b79aa5426443d37","bytes":6495,"sha256":"d8eb74a4a965ac99fd75702745bde8023c0c2954952e3259fe91739a29514805"},"status":"CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY","source_entries":0,"type_entries":0,"admissions":0,"consumption_delta":0,"actual_observer_invocations":0,"retained_authority":{"adoption":{"git_blob":"737545e4e9212e2675baa2e8200ed6d2d9ca96b9","bytes":51744,"sha256":"da02b2ba7f2a373e984dd22d21168e2f24ab9bb8e95fc3854f82b37b7aac869a"},"actual127":{"git_blob":"4f02b3f52166e8990e2f20c9f2b2892ade9b0f28","bytes":524384,"sha256":"c43a7e877c601875faf7708c5a6f4b4615ec16ea6aa0c7398654c8672b5746da"},"current1033":{"git_blob":"708a03f97f0c1bbef749111990714e67cd05c71a","bytes":52313,"sha256":"20874ead933eef365025266a2bae914444ad63896c9b21e06838a8218d721665"}},"all_selected_sources_remain_unentered":true},"prior_native12_adoption":{"git_blob":"2e001c14b733a1586bbc3c59a88cf0d230514521","bytes":36316,"sha256":"9cd2bef2690fa0ac4edb1e3d8e043e2e61645ca2b15592bb1b0899d1b3104031"},"prior_held_base_safety_adoption":{"git_blob":"18824a3472d6f46ea179a80c35663500ea47acee","bytes":22204,"sha256":"1adbadc1c7a391d15690dae59f4f89e034fe54380f16716f7602b1f70e70040c"},"actual_evidence":{"observation":{"git_blob":"115ad2b0925d1317d6d5f0ae269dbecac9a62c7b","bytes":108968,"sha256":"d453da7733e01542272137ccd5b75ecab8e650c2d7c219ad86efd7eae569b64e"},"observer_input":{"git_blob":"b5bd077ec9e3685b7f004e9d27f52ece7bdd63c8","bytes":48358,"sha256":"ffc11a6210740dbef49049e7a77007a3e483e2d07e49815ffd96c4c660a0eb17"},"member_readback":{"git_blob":"aa80013adcc74b2140504e54adb122fa94eff8dd","bytes":4448,"sha256":"ac2182b3d14d89964c2c0d89ba7b498ffc2b54e42790ea3b7c7be2ec1b4c56b4"},"initial_member_readback":{"git_blob":"e2423e09166233b31430dc0a6ffc0635b906930f","bytes":25235,"sha256":"4e0b908ce4ce9302be86fb33d16cc1cbbb6067329cf39ef087bd7a379d2c96a0"},"custody":{"git_blob":"e0d8c489ae9cf1a86a953cc5ec178f58a7ec187c","bytes":3607,"sha256":"6e6ac4d7247711559ce3919d7322e886bc7a676156aab88be95cbd100103b67a"},"physical_stage_readback":{"git_blob":"31e2f651994822cfeb0edc28dee921ff550007af","bytes":37842,"sha256":"c34a6cdc4d4f80427482ca35b26daf5e1676f0cb885c412b88ff35e6c1d44a13"},"companion_stage_readback":{"git_blob":"9f9b68bb15d1c893ef1dc8fe3b816eb3e825df7f","bytes":6100,"sha256":"117f527f0e09318d07a6e875f5834d3e80030ef178b7c8d50ec3406420abe012"},"observer_receipt":{"git_blob":"24e3330285000a80b1a40792d8933e521ca8845f","bytes":1328,"sha256":"ebda7b797ea81e84f9039681c49bc41880f3040833fcda46ad6f017a6a999ffb"},"observer_entry":{"git_blob":"19bddbb3424cb082c0620301e118c8a2acab5306","bytes":1773,"sha256":"fb163b9febd2654ba66150ed8740d6766bb16ed97e131f3331ae4c79c05a0e35"},"original_log_receipt":{"git_blob":"7c44a80d41ad6c6f11d18cfa8e51b83cb6e97607","bytes":885,"sha256":"d2314bb1f2add8fa7be7c1da46179da7031dd9ac308b6857c7c1f9231e4624f8"},"original_log_entry":{"git_blob":"86d7a0e30b57a48fc9f697a6204984554be5dc73","bytes":404,"sha256":"f1b675c44f26ee760762a053fcf113afd096e4511c456b01b6d81441dda1bb99"},"raw_tree_metadata":{"git_blob":"be3d15a46e71a3e8281a9d6714bce6c8edb624e4","bytes":27344,"sha256":"bd0830ca1002b7af6554dd53a5c895ea6648eb6604a511d13bb46ec581b4f5e4"},"physical_commit":"c5618937904040b9c93fa60519789bd2e1f90ee3","raw_tree":"ce8ada427945f82035321611caaa69e279a045e9"},"observer_execution":{"actual_observer_invocations":1,"complete_results":1,"valid_results":1,"original_job_log_requests":1},"prior_native16_observer_execution":{"actual_observer_invocations":2,"complete_results":1,"original_job_log_requests":1,"first_invocation_status":"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE","first_invocation_completion":"NOT_ASSERTED","invalid_serialization":{"git_blob":"0967ef424bce6791893e9a57bb952f80fd536e93","bytes":3,"sha256":"ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"}},"prior_native16_observer_history":{"observer":{"git_blob":"ff0d8877452e0e2e1b3f5e60d5b1105b4d207a24","bytes":29366,"sha256":"01b382470205df761af52ba423549117c15d60f01e8a7d8cc2d7d8bc6587b8f9"},"plan":{"git_blob":"0c2253aa9c204ec2b66b2882ec1419aa23f36c3b","bytes":199180,"sha256":"66935364388ba11ee46d2942162ce33687d41fb042a49d98dd16ed6160edf7a6"},"input":{"git_blob":"e5cc0fc760b0433c7d93097352f3cbaea6dcb622","bytes":41191,"sha256":"8f74217b4d397cd68da02f0afec94beacca6eaec7cc7ad83782d277e67436785"},"valid_observation":{"git_blob":"c3385d0d457f3556ba036fcec99f566839d50c08","bytes":89029,"sha256":"40cd48ea1b06a4635a27cd81f2b4a19f8da5f08c87ee5a46ec84cae182f4d8ea"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"},"ratification":{"git_blob":"4d837c8e839728dc9bf1c096d27c7f9984caad6c","bytes":3897,"sha256":"4447609be3ab827a1421101e92e682ccd413fdbaa3f1aefd568ad2a015b7fc44"}},"prior_native17_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native17_ratification":{"git_blob":"b257cd6900e2b524fa525d7d11575f766068309f","bytes":3724,"sha256":"42bfb8ee5a499ef565c48d0037e4489fc86da037ae4983d6ec2f1504e0356f7e"},"prior_native18_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native18_ratification":{"git_blob":"4c893c6a850becf69f18b2ca03cc345866f2bcb0","bytes":4057,"sha256":"c93e30e06af69a501754e8c62d5ba3bbaef98df5c4f9faaf201b2fc541cff10f"},"prior_native19_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native19_ratification":{"git_blob":"5d7cae83d7adfbabef03ec04eed0755036ad6c1c","bytes":3985,"sha256":"d2d75033eeab0036323ac3b6a033f58d52378e2e4f28850c9bba2148ccfba91d"},"prior_native20_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native20_ratification":{"git_blob":"657d6c000f8f4923c84dda6c8cdc3bd4a2955bf7","bytes":4696,"sha256":"9270d0b9f4683c1a017b8c5ff379b4629221f1b8f599a5c8ebe2d5871e24d323"},"prior_native21_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native21_ratification":{"git_blob":"b2fe4f45c4086850145ffdfe8e282f10ec8ec039","bytes":6056,"sha256":"b34726bd01aee22d88dddff1943561a8595c75c09826ba50eff302cc196a43e0"},"prior_native22_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native22_ratification":{"git_blob":"ce506f15df7d2e8ca019f88652f61231b589356e","bytes":5402,"sha256":"2c417177fd5a4e5a75a415da357f187af41aa6cdbeebb312059f6c797dd74c7b"},"prior_native23_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native23_ratification":{"git_blob":"3ae00d0e092328b95a13249ba4ff5b257f083779","bytes":6008,"sha256":"8d79fee9fa9a38b0264c5e6d5d5d81245847093be62103e74bad2bd074a87e40"},"prior_native23_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"activation_receipt":{"git_blob":"4032717e17b1db7d9d83ff2beb39b6894cb14d0e","bytes":3863,"sha256":"cee75369c025fa003844a29e5c26367668fe5da35c5f30656d45f63f6e16e2f8"},"lost_CAS_no_entry":{"git_blob":"7f8c92af2f650c1c391c8acf081c232ad6500737","bytes":1001,"sha256":"7d179abe8249939286003b57970e9ed74f7121e8e70050ef470ce14fee585856"}},"prior_native24_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native24_ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"},"prior_native24_data_adopter_history":{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}},"prior_native25_zero_entry_history":{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false},"prior_native24_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}},"prior_native26_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native26_ratification":{"git_blob":"5a8cae0bb3626bc63570f8623c7d649739bd6e56","bytes":14858,"sha256":"36b4e4e212fc50593863489755dfa17a49e5f1d858046dc62e1ab2ebb62e0513"},"prior_native26_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"3c35917a3f611dc2dfa61d035e6073efec3c7e78","bytes":1860,"sha256":"5fa47fc8f16121ee7c0c74436b94e6acd4f8aa124847677703b80cc101dd2c61"}},"prior_native26_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"306eec71390a486e5002ca44df56e8d3b5ca5775","bytes":4056,"sha256":"b239f8b6f92c160156b3733f536737791542f0a03628c75a1cb95668ae4bcff8"}},"historical_native24_adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"prior_native27_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native27_ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"prior_native27_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fa89b161b05a75a42dc46076c299c0d6ef900a52","bytes":1950,"sha256":"8ddcd1fabfdb803072c2a0364b037bcd067df9793534ae4d2205781af60d512a"}},"prior_native27_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"origin":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}},"historical_native26_adoption":{"git_blob":"6e0d52122235e2740dc67e5e5da6d041aea0c832","bytes":74256,"sha256":"acd42a2e486693f349d3247e12a0c726d92bc6f3022265ed0c5919d22a37c2cd"},"prior_native28_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native28_ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"prior_native28_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fdfccf2a90314687ac42af5ffd28cbe3bc878a3f","bytes":2014,"sha256":"c7afb3cb417c56ebdb20aec6ef297912fca763aab3b14a450b7b296c36e663a2"}},"prior_native28_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"origin":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}},"historical_native27_adoption":{"git_blob":"78826c7bff553ec8756c1a9eb7ebd97258d77418","bytes":65174,"sha256":"673dd9a230b2bf7a830bd0bd4469043ea3d9ba6a6a3889f45a42d4f77c73bf4a"},"actual_physical_checkpoint":{"commit":"c5618937904040b9c93fa60519789bd2e1f90ee3","tree":"d0344caa1851071cf5420af50a584087baab7bb3","parent":"e44f45d837e85f38edfd4a7dda4cd63925d86624","paths":192},"actual_member_prefix":"research/checkpoints/494839-finite196-native37/original/","prior_native29_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native29_ratification":{"git_blob":"cf601f9d9a09176e7c9e8081828df4ba4cd70d99","bytes":50596,"sha256":"ec5021b142cabe9fbe55148706669af0c4f118e4388dac5b3884688a711071f7"},"prior_native29_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"0fcb517056abbef54111d338b5840cbe8d6f40f6","bytes":2398,"sha256":"3abd61f6c67f774a33753ac906d924bfb0247eeb4946b92895d820a94b2ffef1"}},"prior_native29_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"ae73cf14d249530ede3e43f4dbc67281bb0ad4a8","bytes":1843,"sha256":"f0a4edfc4eadc2e8758ae48159ecd0c87602ac05a0ff69d05704ec2be5d403c9"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"35254a0496051e04b74228aa75402744d83ec5b5","bytes":349,"sha256":"e699ce6c06d6d0a260834c47fe013a1de3fa9d98bb12729c8276505b579399b1"},"activation_receipt":{"git_blob":"2d0c311192a59b807505f23a380c042f60ed36eb","bytes":2697,"sha256":"7f5fb6fb0cc3289200262c0b4dfc9200779354219710159f4ba79066480e3e62"},"canonical_path_readback":{"git_blob":"fc0a09d1767f0fe84564c5e9147cc0feb8739ae4","bytes":1369,"sha256":"7932477c626d1e4de7888d9ed7a82c69ff8ff56b920e2769e3bfff13587afda7"},"qualification":"The first call failed on a read-only uppercase-path lookup before activation creation. Root added the identical controller blob at the already-required uppercase path. The second publisher call created the sole original native activation; no compiler replay occurred."},"historical_native28_adoption":{"git_blob":"f09d7ee1111db9b04831cbc8e6328efc01042000","bytes":65653,"sha256":"24658d4272f9a31689c11b4fa9fffb207d24319a1a711dea855c777036db153e"},"control_publisher":{"git_blob":"a85abd2904e292e1912f298aa5c6584193e811a1","bytes":5163,"sha256":"581fba6eb4d4aafac5d6f36d87e745b84039379c2e6d6359e9844f4eb977eb3a"},"observer_interface":{"git_blob":"13a36bc141eb3f5e456ed9f59cb3fc899c07cc9a","bytes":10340,"sha256":"a14541930ad7c987e72a144fd4482dad35fa43e0d3925d50daff8925817aac7c"},"historical_native29_adoption":{"git_blob":"e5fb1b1d7f6da1840294872fd4c2e282f1a18422","bytes":127527,"sha256":"17b6cfa949e4369bccc4d2ae14653b9b4d30c1ac11365c92617073d6852d436a"},"prior_native30_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native30_ratification":{"git_blob":"f2ca998e11cfce605a716f6e94e87f813f6d18d2","bytes":40806,"sha256":"607e58bcf9a63f59eb5f4f2c72e064a57bb70e26f60811eee3aa6a0b3a4605b5"},"prior_native30_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"d428dec337ec71c69ee86b56a640599db619af81","bytes":2433,"sha256":"ed25deeaba8d1b4d0953f23562c72ab369e4c1314a52f850cc9e117e5b4373c4"}},"prior_native30_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"04faf0c46016a1d14883d29cb5003e07052c8c81","bytes":2916,"sha256":"eac93167a72e182b4a895493b8c1967f8aa511a718fb383a96cdf500b41755a1"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"4bf40d6e7825cc3f1b465944b2a6536f6c959979","bytes":349,"sha256":"5fef2733308733afeea838f7edea7f0bcdbaa3b44148a1a36478ac719936cf1c"},"activation_receipt":{"git_blob":"648678119768f85f38b6784c7630dcebbcb3ad89","bytes":4823,"sha256":"4000b5661ffdbb5f6b8363295529c4ca02f45415150c3e76d774ceef78c66843"},"initial_stage_checkpoint":"ca4462d51a299246bc5b7ade12570d35508683ce","initial_stage_readback":{"git_blob":"cdd61922caa7e2468617020b835f013302d5c7dc","bytes":7883,"sha256":"4ae296a8c3c8c612c6c473b2b34d54103d048c715269d04f78063c3342fb2f9c"},"first_failure_actual_parent":"3224640daa93eb84b2ab8f4abde696312d94cd32","actual_activation_parent":"5cd543ebca036632f84377b02bbb2fac254fad80","actual_parent_checks":[{"name":"controller","path":"research/checkpoints/494839-finite196-native30/CONTROLLER.py","pin":{"git_blob":"080c8d5a6b85a9a93c499ae7c1eb1bb683bd85dd","bytes":367131,"sha256":"2cde231693ad358abebb110798f26f3e161552a9b0db84797230f63c25c2f164"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native30/MANIFEST.json","pin":{"git_blob":"69699e1b2e12e88fd999080a7e7d4d31b80b184a","bytes":120984,"sha256":"9828517b78476026e5fd6665efa622f7dc4583ed969d8b422544624cc22b439c"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native30-once.yml","pin":{"git_blob":"b9b3f8e6c2405a26148b01ef7c62a544bb6ede6b","bytes":2733,"sha256":"ef3e2da2c9dddfb8e88f06567494522b441f3a4d7363005dec49b53c4879974d"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native30/PEER.json","pin":{"git_blob":"c75f9a09fed7378cf8b6d31bd4dfc54eade3cba7","bytes":7183,"sha256":"605bd9fd6e2fdac6607e789056c832d0168be96c84c853a74eda39e30ce25030"}},{"name":"release","path":"research/checkpoints/494839-finite196-native30/ROOT_RELEASE.json","pin":{"git_blob":"91eb20a9118753d365a23bc8cc52a170e5a4ec43","bytes":7906,"sha256":"131fe41c33fea6e087138f523b89dd6dd2822a54173e84ce87713a847a301186"}},{"activation_absent":true}],"qualification":"The first publisher call stopped at a read-only controller content fetch before any activation, tree, commit or ref creation. Root then read and hash-matched all five immutable files at that same first parent. The unchanged second publisher checked the five exact controls and absent activation at the later actual parent, then created the sole original native activation. Initial checkpoint and actual activation parent remain separately identified; no compiler replay occurred."},"actual_summary":{"status":"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","comparisons":1018,"findings":[],"selected_sources":9,"restored_providers":195,"source_dispositions":[{"index":0,"module":"P196.OriginalMotifScalarMinimumStockReset","source":{"git_blob":"4286866b144b40aa3a6bee4e8eaff28c57918ef8","bytes":31331,"sha256":"585e2723860ca91a1ac443511a2e029199d947cbc84c54882bf59073a84b38c8"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":1,"module":"P196.OriginalMotifScalarMinimumStockNormalization","source":{"git_blob":"09508d9cef59830f9196bf6f8c7c64751864ef4d","bytes":25667,"sha256":"4cd4ed0acaf28f58c55e45abe9f893ef43908ee0f72150f990904bdb4c08528d"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNinePrefixBoundary","source":{"git_blob":"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77","bytes":27476,"sha256":"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":3,"module":"P196.OriginalMotifNineCapWindow","source":{"git_blob":"79471d27c1ffc183b5772b119012d9e4a9804da4","bytes":14008,"sha256":"472cb29299ae1df2f1a7482acbe478ebb10f039ef9282692acde1738d15fa570"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":4,"module":"P196.OriginalMotifScalarNonresetAnchor","source":{"git_blob":"c102939a922236f76aabd3906d6cb5fc5ded2a79","bytes":18045,"sha256":"a4e25137adfc0e60f9cafcf345881e25e423c472cf63c1342b386361e9e356ab"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":5,"module":"P196.OriginalMotifScalarTwoPrefixObstruction","source":{"git_blob":"86dda912dbaba1bce65862cd6bda4451515cbeef","bytes":16554,"sha256":"574ab8c83ae252c58ce6e522fc2ccbb8b76a64b7c11391a9e92cc840c7df939c"},"status":"SOURCE_REJECTED","consumed":true,"admitted":false},{"index":6,"module":"P196.OriginalMotifNineCapWindowReset","source":{"git_blob":"f4d077dc7ea489a214806c4676fa45fba50aa056","bytes":5478,"sha256":"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":7,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"9865c99f75564f125363d54e661603fefaa32609","bytes":25108,"sha256":"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true},{"index":8,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"cbab3518f902009c8cbea692bb6b93ccce4345a1","bytes":9868,"sha256":"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c"},"status":"SOURCE_AND_TYPE_PASS_CANDIDATE","consumed":true}],"candidate_indices":[2,7,8],"candidate_modules":["P196.OriginalMotifNinePrefixBoundary","P196.OriginalMotifNineInwardDrift","P196.OriginalMotifNineAnchorTransition"],"admitted_source_candidates":3,"full_type_candidates":13,"ordered_audit_candidates":13,"member_count":80,"new_candidate_object_bytes":3859552},"historical_native30_adoption":{"git_blob":"82b5da4b5fa5f90b296a81417ec2744785229e2b","bytes":95914,"sha256":"73559de41b9a37749b88b247bb0eba4805d993f2248083d0c3a905579ab6cd88"},"prior_native31_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native31_ratification":{"git_blob":"542c111e2ab9176af5f3a49d3f2abb74261b1470","bytes":34027,"sha256":"833c0c4fb4c647847566af6ac2dd158f8c1143ec0f6e7db01b6ed9f51a6be339"},"prior_native31_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"33a964c143801c95e67425da10af7cc9ba7e8e59","bytes":2609,"sha256":"84ddc94d91d5f234a5633fa0d8994213f7beb5dfc67ca11432f1f42692c8d345"}},"prior_native31_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"publication_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"initial_stage_checkpoint":"23dcbffd5b3de3e038ceca60e449f0ba292ea38e","initial_stage_readback":{"git_blob":"f18073170a15a216425a56a6f2bf4ae57d5e65cc","bytes":26707,"sha256":"053a6266c5c2c86e7db1918480f5bab71d770c7f836a7ee900238b765d8eb730"},"actual_activation_parent":"93bdab2b34b7ec889b3dabe8779c705158588d4c","actual_activation_head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"a3b48cc28ed214a23275fddcde282fe42af21195","bytes":5163,"sha256":"e57a9105aa9904dd3eced8feb519c15f59abbaafe277a7f3b31543ededfc76a0"},"returned_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native31/CONTROLLER.py","pin":{"git_blob":"c8d5a19d878a664e0b3cf0c8098a637ac1cf438e","bytes":411837,"sha256":"fb5e7f9fb6821017af4d48fd73bf8cfda9aeec5852e46cf66ec02211f8884f61"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native31/MANIFEST.json","pin":{"git_blob":"d85672c468e9d4b87161de53412ac6f2f623ad35","bytes":120195,"sha256":"a7b1ddb08eded3f35691b91f8d4dff7d3d2f07b7eb69f1bc4a2b5920b5c31393"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native31-once.yml","pin":{"git_blob":"c55ae459f4e1287297116a4c14131a1006652bae","bytes":2733,"sha256":"79fdf9c100d9fb6e0b33b62a06f0caa03e87981088c49800c560f90e7a3b504a"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native31/PEER.json","pin":{"git_blob":"87f962ccaf87a9ca34d550f3abaee6c74d3c4b0d","bytes":10607,"sha256":"c5a9c541acdac64f4bc8f32edf0da6bbc6b4ac6a408c268ee452afb703064b7c"}},{"name":"release","path":"research/checkpoints/494839-finite196-native31/ROOT_RELEASE.json","pin":{"git_blob":"b34badb2d08fe04ab679816a3bc011b14215a32e","bytes":8025,"sha256":"b0b72286643c25815ddfa05284eddefa0dc1f36bf01222c66b0f41db5893ea6b"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP743 and the later actual activation parent remain separately identified. No publication failure, retry or second publisher call is inferred."},"prior_native32_observer_execution":{"actual_observer_invocations":2,"complete_results":2,"valid_results":1,"source_specific_invocations":1,"source_specific_complete_results":1,"original_job_log_requests":1},"prior_native32_ratification":{"git_blob":"0df945e34d692a437cacb3e0ea41e343b8fe9a48","bytes":33099,"sha256":"0e096c2007ba05bbc7a122be06a7402b9b5fabccb241ea134b2c5c032a3009d4"},"prior_native32_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"7522c309ebedf79ca7b0fb92453610c7a1d438d6","bytes":2708,"sha256":"6b2a1ea0029add48a92fdeabd3638c054d764f45c73b06a4a8cbf938be4afd0c"}},"prior_native32_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"publisher_entry":{"git_blob":"a6a33a6ba4856c721081b0ef417d2da77df5170b","bytes":1870,"sha256":"95faea8f8c7190a854892405660926ece3db1c5e43fc454048647ebb35fe5f64"},"actual_receipt_schema":"P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"initial_stage_checkpoint":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","initial_stage_readback":{"git_blob":"1d0153140c2f8a7ccc81f60b15676940241bacf0","bytes":15621,"sha256":"984e973ecb519f9dbd77d6ab95bf17f194c365ad2e2198bded275ae7baa1cae1"},"actual_activation_parent":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","actual_activation_head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"6eda0093252eecf097bf57c3c485dcf58cb415a4","bytes":5163,"sha256":"d1007d39e8db771e404ed644e61b0b1c896b157c761bc7158863757c5288ec4d"},"returned_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native32/CONTROLLER.py","pin":{"git_blob":"22605bec56631e6ac9ae981ca5787f03f9065f5b","bytes":459619,"sha256":"bef92c3660fafb8df0f489a4fe9dad299fc56f68c5613f0266df60ddf2ce9851"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native32/MANIFEST.json","pin":{"git_blob":"8a511c9a55188572671ac3e2ae59c9829fda797a","bytes":128336,"sha256":"15a981a7d1c1795558c80842b41acb0f2cb37cd37f0a4c72e319e918c10969c9"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native32-once.yml","pin":{"git_blob":"4bdfc1474fecf599e5d8684190ca99d77657bec5","bytes":2733,"sha256":"82ab0918083727b595a7dc61e3c28fb2a01b81b891803c745916d4ae135733e3"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native32/PEER.json","pin":{"git_blob":"b26ea2db439f63155b510e5e55f3c7bd4aa4b3ba","bytes":11969,"sha256":"8f397e7e145015ddc31da57341a371dae0d939b049522acf23799992df09a9e4"}},{"name":"release","path":"research/checkpoints/494839-finite196-native32/ROOT_RELEASE.json","pin":{"git_blob":"6d72c4ad3d1cf3347707560f4184bb85b2757ba8","bytes":9685,"sha256":"756ea72d80bd1205221d101199e90b9ea7cec0929ecb9e593942aef92ef5018d"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP747 and the actual activation parent remain explicitly identified by their exact records. No publication failure, retry or second publisher call is inferred."},"historical_native31_adoption":{"git_blob":"f92ab72f2dd61309cf85d003b27b35e030a903be","bytes":85916,"sha256":"9bd8675d8aad2e203f9b89c0eea53351820cbc986403bac7e1003d5fb04f9b44"},"prior_native32_observer_history":{"first_invalid":{"history":{"git_blob":"92bbc5fbc31c61a4aeae6340f61d66fa9471d7c7","bytes":5827,"sha256":"bfba3cc6e57be10071e104cc6eb59ecfb1bed7ef6e9b468682f83557b21a3b4b"},"result":{"git_blob":"d60fbdae8f7647daece8a63fbfb855b6df520bb5","bytes":86090,"sha256":"e63d7b6ea25bf14385a0309391a272c4f77b4d91d3d0aef13f0b70de6f344e79"},"receipt":{"git_blob":"08f29c5a72ee7ada48af4ccb4478b8ce32e6ee81","bytes":4699,"sha256":"fae0639b979c8c8c546a27f8a0fe4e0e5e358549e389417a89257ee29c460896"},"entry":{"git_blob":"25a7b3daa7ebb3bb0c506cbb7efb9da41dff7b86","bytes":1058,"sha256":"688cf0e70fc2bf8d22aab6b90703de6e78066c6fb26acca427baf643fbf1274e"},"source":{"git_blob":"9765059fb149d54d93085b53953a9e220f4f9d07","bytes":29366,"sha256":"71249c9426b415085c4f33df31a2855707e6445025d38b5bd5f9d741d841cea9"},"peer":{"git_blob":"ef2aa8ea904c579065024b7c80af312fc55f773c","bytes":2612,"sha256":"b6bf689545b51b928d3bd10aff5fd6f222b7b46f8f3bd1c2a50d23b1c0cd29ea"},"comparisons":874,"findings":12,"actual_observer_invocations":1,"complete_results":1,"valid_results":0},"source":{"git_blob":"c77f20f206d58ec4b0afcf35d291cf9618f9b91b","bytes":29366,"sha256":"5a663df8147fbbe9b186dd2347cefa665780779ab06c7d326762a65528c991d1"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"peer":{"git_blob":"1967fbaa27adec61e4fe03bbd23eeedb355b07ff","bytes":2307,"sha256":"8ea6039d4542c49f4836e487e6cb1c855dc5911885ce48273f29901112fa22f6"},"valid_result":{"git_blob":"c2da858fb22bb422193cc0dac94e7bf3d51ddf11","bytes":97055,"sha256":"e933e3437e5529527bdf8a60d2766f4c4d687eab5443dee8e7b88acc14398626"},"valid_receipt":{"git_blob":"88c976100f1711043b91ef99aa58205f5a3cccae","bytes":3566,"sha256":"cc4d81eba1bcc0725956b26688a386be1b1b4fd635c038e4bffbc800702e6457"},"valid_entry":{"git_blob":"b02f8308f123675dbdd2d8efc7951e43a784f068","bytes":1324,"sha256":"4618de5ee9befddce35190b7e3ad66ebef5e7cf274c53927f6dfcd19da965a78"},"custody":{"git_blob":"ed762a6e9404b8f261b0fc78ddcadb9e8b844af0","bytes":3826,"sha256":"551f974e628932119abcc826a8cecf50ff8adcd76c2e89d4bd83aa5043c3ae86"},"origin":{"run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1},"repair_inverse":{"git_blob":"f27e7d606a9dee0e36bde6786f999b03626605a0","bytes":62163,"sha256":"8ac2b3594bdedfd70869f281a682d41418f73490fd5197f221a1533f4511c86b"}},"prior_native33_zero_entry_history":{"closure":{"git_blob":"60f517d0702d89b3757e73c0f30b6de0a76525ae","bytes":9172,"sha256":"cadcbd7e593c50ebd97669d3f23c6929bd8d6bbb0f21ed3d1eebe40611aa787d"},"history":{"schema":"P196_NATIVE33_ROOT_ZERO_SOURCE_ENTRY_HISTORY_V1","status":"CLOSED_PRE_NATIVE_CONTROLLER_FAILURE_NO_AUTHORITY_CHANGE","origin":{"run_id":53244583877,"job_id":164887472710,"head":"c7d813152210987f2211b5e3c85e12461c44b8c2","stage":"cd852e5fc8fb3dc24735437fd6c4732e1b4a9be6","attempt":1,"run_number":1},"publisher":{"entry":{"git_blob":"d4082a75720b39811ca9758313562dc27689fd49","bytes":1963,"sha256":"6573788da4a82f744a5424bc02f91065a4d0a59194a74ec0f148b951f34b297f"},"result":{"git_blob":"02b55a1a2619627ee18a85eefdf25e21a90fa262","bytes":349,"sha256":"c7d753fd2697c17bb79fd15497029f163e26225a6b6424408ca9fc16bf6cc7dc"},"receipt":{"git_blob":"d8f0b5f59c3462a7de1cbc72a1275c89e534f81b","bytes":876,"sha256":"02a451fa5799047adb9517f489f948ed2ded645b325321a9753aad95c7d6d952"}},"original":{"result":{"git_blob":"144a30582ac9a233bc6a6929f7ee90ea210e0ba9","bytes":1107,"sha256":"46d4efa74b3ed3f0e4ca99e9754d2b89c462c00d422e4fc7abef461ebd7128a7"},"inventory":{"git_blob":"7caf0eafdbe8ad88e144961933900b07456536fd","bytes":1214,"sha256":"3f7c030a055c6c93c88e53371e91008b9767f2c351081e2a94496596af05e9f7"},"raw_tree":"3083e5cce2d340a4b13cc888a3d1324d480498e7","log":{"git_blob":"f754f9d236244010623ce4d66cda9cc7bccb69a9","bytes":8848,"sha256":"6f2d6e93e2a37ee6078d243e5f50296ec28f11e65b1ee41cb81601dabf46845d"},"log_entry":{"git_blob":"c4957eed4f3d9e0e51775602ca52a7efb0451d4c","bytes":510,"sha256":"b5aa9ce3d284ca585d473ca9c945dd80c88227e313d8088d4655f1332866d042"},"log_receipt":{"git_blob":"781395a27faf51bef5996460d892031f9fafd6c4","bytes":689,"sha256":"da22aab633a0e4f81283d98ebe94f93309bab2698ba896c20700cc64dab6c051"},"files":[{"path":"ACTIVATE.json","pin":{"git_blob":"2b6695e212a5c2af73f8ceb608a621deaed78236","bytes":1247,"sha256":"63154ef85210b71810d73d0f81fe9be3bafa2ae4428041573fda646c33d7c767"}},{"path":"ACTIVATION_CUSTODY.json","pin":{"git_blob":"c56cad2314940fb1c27ed618dd0f18d8e5c5f9ed","bytes":1306,"sha256":"365b8ef72ac8c695ed1294aa65105e3a756b075ee93194b196b57292ac4a93aa"}},{"path":"CONTROLLER_FAILURE.json","pin":{"git_blob":"45221245c21cdacdc23cac6e577b0dd59d255cee","bytes":1066,"sha256":"0fe4efb2b99a7d8cdb0d4786860a24db416d3872f8819e159e84953bd2efbc2f"}}]},"failure":{"automatic_retry_allowed":false,"consumed_markers":[],"error_type":"RuntimeError","message":"First189 complete provider rows literal plus three exact source/type-qualified object rows","traceback":"Traceback (most recent call last):\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3957, in <module>\n    exit_code = main()\n                ^^^^^^\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3811, in main\n    m, providers = validate_inputs()\n                   ^^^^^^^^^^^^^^^^^\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3513, in validate_inputs\n    require(providers33[\"schema\"] == \"P196_ACTUAL192_QUALIFIED_PROVIDER_TABLE_V1\" and\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 26, in require\n    if not value: raise RuntimeError(message)\n                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^\nRuntimeError: First189 complete provider rows literal plus three exact source/type-qualified object rows\n"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":3,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"95f931e38b8907dd483605fd1ab61492a3323811","bytes":23184,"sha256":"aafa5a79a90ba30b5c2495207a38b3bde597d8cd8dfe4f5a46b94faa90b506dc"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":4,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"763f5d618b19a896d14ce171aba05cf6829102e8","bytes":9698,"sha256":"d6e33daa77c90dd6de5670ac5e51aa78c10abc643a5f8503ec5e65dd681f6f73"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false}],"execution":{"publisher_invocations":1,"controller_workflow_runs":1,"runtime_install_invocations":0,"prior_provider_compiler_invocations":0,"source_compiler_invocations":0,"imported_type_invocations":0,"original_log_requests":1,"actual_observer_invocations":0,"actual_adopter_invocations":0},"unchanged_authority":{"providers":{"git_blob":"7f32f927023d9216a707089157d6717bcbcc5702","bytes":904918,"sha256":"976500d6f7da63d3c8f144ac96589d61c67a0e4fa1b81712c4824d8a73e39fc0"},"current":{"git_blob":"ab0498133771babb3e7d6b86ed26e20ef0a2606b","bytes":57539,"sha256":"065c9754142d6cdcd7cf3b324c0da20706c0b9b66f4419526f50be67c8c4ccf9"},"adoption":{"git_blob":"e191f729c0288be5db6088278b9d73318d67f1d7","bytes":93965,"sha256":"e0ecca6ced092c49fb29bf8fc6513d75a694cc5c2be4b73b4612b8ddac3a50d3"},"ratification":{"git_blob":"0df945e34d692a437cacb3e0ea41e343b8fe9a48","bytes":33099,"sha256":"0e096c2007ba05bbc7a122be06a7402b9b5fabccb241ea134b2c5c032a3009d4"},"object_bytes":103566304,"provider_count":192,"source_identity_count":1125},"new_adoption_created":false,"comparisons":14,"mismatches":0,"checks":[{"name":"actual original run and head","ok":true},{"name":"actual three-member inventory","ok":true},{"name":"whole exact original files","ok":true},{"name":"raw tree exactly original inventory","ok":true},{"name":"activation full value preserved under canonical serialization","ok":true},{"name":"original consumed markers empty","ok":true},{"name":"failure exact validation branch","ok":true},{"name":"validation before runtime, object restore and source loop","ok":true},{"name":"all fixed five source identities remain outside consumed1125","ok":true},{"name":"actual original-log request once","ok":true},{"name":"actual publisher once","ok":true},{"name":"existing authority exact unchanged","ok":true},{"name":"actual outer key differs from failed controller","ok":true},{"name":"no restored binary or source output in actual preserved inventory","ok":true}],"repair_obligation":"Correct only the erroneous outer prior185 key to actual prior189 in a fresh controller route; preserve nested historical prior185. The five untouched source bytes remain eligible for their first actual source entries. Native33 is closed and must never be replayed.","mathematical_status":"No new Lean result. Original196 and unrestricted original all-N DFA remain open."}},"actual_metadata_prefix":"research/checkpoints/494839-finite196-native37/","current_native37_publication_history":{"status":"ACTUAL_ROOT_PUBLICATION_COMPLETE_ORIGINAL_RUN_TERMINAL","publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"431791a53663750e9e1a0752cfa44644fce2e0b9","bytes":874,"sha256":"79ad8006f1ce7d061b4877c6f515bcce8935bbdafbbb406a7b6b0059858d8f2a"},"publisher_entry":{"git_blob":"082de52bf14f19bcb88eb4624f0d44b4c4161aec","bytes":1958,"sha256":"483feaad6e4394cb721db58020970efd0291cd5e1f79cbb05ad791f49e098603"},"publication_result":{"git_blob":"9017f1e28d1fc814edf47cedfedece010a7c8965","bytes":349,"sha256":"a8409b9afd5b6585247a80cd395c2ce4a5d0c3b909678a84a36f7cefa534857c"},"initial_stage_checkpoint":"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed","initial_stage_readback":{"git_blob":"a0fa8ba09d4460fbeb326127471e4bcb5840fac1","bytes":17740,"sha256":"7fd5c069a0f6099c5043ec06e60c7a98778cfaee91d53ceb9984218b3e7d3c56"},"actual_activation_parent":"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed","actual_activation_head":"6eb629de7f4bba90658a8d8b06033bddc0bcf978","automatic_retry":false,"qualification":"Exact Root publication entry and separate result pin authenticate the single actual Native37 origin. The completed data-only gate remains separate, with zero source/type/provider/runtime execution. Original terminal outcome is mixed; no admission is inferred before complete byte observation and Root adoption."},"prior_native34_ratification":{"git_blob":"f2335638e6efdea803cab5cdc39f8da62b1a8e40","bytes":24306,"sha256":"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d"},"prior_native34_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"valid_results":1,"original_job_log_requests":1},"prior_native34_data_adopter_history":{"entry":{"git_blob":"31eb648892d48e23111a5747ca747c3cbe8ea97e","bytes":1486,"sha256":"835b0f2d94cafc3151195a7e2f4936e94125288effce9ab9f86e814120015eae"},"result":{"git_blob":"1bde0f1e2b545fd26981f99394c5350dac6fc4bf","bytes":2424651,"sha256":"4d4f9290370270800ca584c2befb081d2301ab3ba49a5850183c12bfe5db77dc"},"receipt":{"git_blob":"a83c4d29f26b72781e37697b39f4a6bd774fb3de","bytes":2044,"sha256":"c423dead7da41d8b2f0ed3a0a2ec57e44004aca654a5c12df90080f236d9144b"},"Root_peer":{"git_blob":"5700dee5ec3ecdbc5e3e2b704386dc7d2e0f898d","bytes":2098,"sha256":"48d9f2ecc9631a9ab4cabd9d9aad40a02317e0d64fa2470903868c10a0d526d4"},"actual_invocations":1,"complete_results":1,"distinct_results":1},"prior_native34_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"8629cc8059ed8a2587245a80100f75c7d5240130","bytes":875,"sha256":"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a"},"publisher_entry":{"git_blob":"6fca13cb5433571fcfefd6edcc31e456fc851d36","bytes":988,"sha256":"1ad717d8ae40c48f8c9e360b96e91abc7bf3b7e20c19f693822a9d61f0c1d839"},"actual_receipt_schema":"P196_NATIVE34_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"path":[]},"publication_result_reference":{"record":{"git_blob":"8629cc8059ed8a2587245a80100f75c7d5240130","bytes":875,"sha256":"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a"},"path":["result"]},"initial_stage_checkpoint":"fb8455d7c41cab45537f9f031881cf66c4e1accc","initial_stage_readback":{"git_blob":"c1cac16bc79c10aeba33aeef2674b29bd13a62be","bytes":18105,"sha256":"c7d5a2beb548fc00f884491f3dfa26f5c53806989e6471bed7036be3f24be0b1"},"actual_activation_parent":"086d7eb2d3838f3eadda07e191a174e11d95ced2","actual_activation_head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"5b54da48c35331876f808941b5f231bb3432771c","bytes":5163,"sha256":"2a16b0a61bea5cab9ede659a41e7f35fbb7340f913db0a41dffe82e9df9f89cf"},"returned_result":{"record":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"path":[]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native34/CONTROLLER.py","pin":{"git_blob":"1e533506d333e09948666d9e3d199bd854fd41f0","bytes":536747,"sha256":"3625df53b9c3dbf8cab085f56e2382c67c2a8efa8bee689f3186c4a757086fce"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native34/MANIFEST.json","pin":{"git_blob":"5d9e5b5ca31474473e1a1d3a9e80b4b496be3c10","bytes":136737,"sha256":"c9f2c9d70012b5b24fb6ebc58d9ce2fce99f133efcd44db074aa2f76cba1b4a6"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native34-once.yml","pin":{"git_blob":"0458ea6dd30b754c68e7cf8859b20532139dc551","bytes":2733,"sha256":"4f2ec74cd9a753c9a9970439e8cb8884a5bffbeeb08f1be720010b0ed897c272"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native34/PEER.json","pin":{"git_blob":"5ca340b74961c52ab8b4418876292a70a8d29175","bytes":4422,"sha256":"e8bd87aeff2489be368b3d94f00b249dd794be4cabd6f2b33ef8faef0879e2cd"}},{"name":"release","path":"research/checkpoints/494839-finite196-native34/ROOT_RELEASE.json","pin":{"git_blob":"bbfccc954bee12e430ad0c1535fa01aff23b0539","bytes":2999,"sha256":"12cece195f53b780f0185fe403d767dd1f6ae8c313d9beede4afd467c82166e0"}}],"activation_absent_required":true,"raw_parent_check_rows_retained":false},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publication receipt records one publisher invocation and one successful activation. Its result is a separately saved immutable record, joined by the full pin in receipt.result. That full result preserves actual parent, head, activation and six completed checks. The exact reviewed publisher requires five immutable canonical files, flat release bindings and absent ACTIVATE at the actual parent before a non-forced compare-and-swap. All five files are also present in the whole initial staged checkpoint readback. The initial staging commit and the later actual activation parent are retained as distinct exact identities; the successful publisher performed the same five complete immutable-file checks and the absent-activation check at its actual parent. This receipt does not retain individual parent-check rows; none are fabricated. No failure, retry or second publisher call is inferred."},"prior_native35_zero_entry_history":{"closure":{"git_blob":"773964ada8cb1d8f6d737b7d52c807f2ef30ab50","bytes":11155,"sha256":"143372c6e564480d08a90fcc3f468e1cc085a646bddc417862e21fb95a845fcb"},"history":{"schema":"P196_NATIVE35_ROOT_ZERO_ENTRY_CLOSURE_V1","status":"ROOT_CLOSED_ORIGINAL_PARSE_FAILURE_ZERO_SOURCE_ENTRY","origin":{"run_id":53253813352,"job_id":164916941478,"head":"fa4bf094ca0f1810e5234c7949218b627f57faf1","stage":"cb110040087b1bf74963f7cd925877afa402877b","attempt":1,"run_number":1},"controller":{"git_blob":"c89f1f96aa951ae50c89f5de7330083b3dde539a","bytes":603432,"sha256":"bffa13c4353c4b42278b82e1d2e27fb2da64aeadc8794759540eba43629864e4"},"manifest":{"git_blob":"3fba4c9cbbd50a7f470f47accdddd4205f682221","bytes":155923,"sha256":"39f51317cff458378176ac0b4d0628ce59d890988b8f240bfa2709030f207a7f"},"workflow":{"git_blob":"52f12e683c95eb859f11cd34f8ae8ad932c77af5","bytes":2733,"sha256":"e6d267a06be22680c0602d27cbd777a6dfecda11ca347bc6823b54261335ba38"},"publisher_entry":{"git_blob":"6170f7333145b143cc549a6342cd260ddd789075","bytes":1684,"sha256":"554047a190ae29a37a6b4b00df638a9de4afedb9ddc8ae8bfcaa6a1e0ad8564b"},"publisher_result":{"git_blob":"783f860a617437aec5bbeaf7ad1b370da1028c2d","bytes":349,"sha256":"1d819a8da19a05f64cd83997dde19a1c2c3596e9f498a2d2797a4d41ccfae2d5"},"publisher_receipt":{"git_blob":"af71a596dc0fb98b88e5c81c6ab8f83e5a00ca25","bytes":798,"sha256":"0bb1a9a23fd7235acb7ea50fb894163bcd5464108670281920496ea2855b948c"},"activation":{"git_blob":"3c5946e57dc4287d46d2ab9f8f4d1723474b5bb5","bytes":1247,"sha256":"0626daa7938bd219d7eec7684f4953ff9e165c881d11ee32ce9a17c79c019d67"},"Root_peer":{"git_blob":"d8456cae016bbd1839bd666f5f9b338951b5864b","bytes":2493,"sha256":"cbb716364f6c7df0bd9f9c55a28c0e3ff91c19b815362ea485acd4216dbf185e"},"Root_release":{"git_blob":"6484ddb0977d8239d3b7fe2978b0bf887dc0d9f4","bytes":2330,"sha256":"9e696c9e48c1f7e376e6a0e6d5e1437aeabce6b26ca23d89ebc65573abb9ebfb"},"stage_checkpoint":{"commit":"09db1be61660184d02b40b3dc78e54c1df7ef91d","tree":"dba07c7759240fa6ecb3c1eb6488f0fe0df9a323","parent":"553f5bcbc126e4762080750edfaa46d8558c6eba","paths":124,"attempt":1},"stage_readback":{"git_blob":"5694d6c77ba7352d7185bf1779400612082d324b","bytes":24914,"sha256":"dd0809f41eafc6b5eed0c21320e74b9bbc855a26b4bf2f3612ff3d7453d060ad"},"failure":{"git_blob":"a2cd8bbe2bb049d470e0c3fbabf6599c3e9f6e00","bytes":1728,"sha256":"77b34d167bc9372ae74dd7f291ab024de48d1cd9394779157402a59d23db7d2c"},"original_log":{"git_blob":"b2e2f9611619f7e0752234a2dac8b3749409da03","bytes":6714,"sha256":"14a908a15c9c03af14e78a9df8f16dd5e22932852d30188dc56035840e22144c"},"original_log_entry":{"git_blob":"cb3d592f34d0e00db5b278d50cd4c13494f2d020","bytes":343,"sha256":"c36d5de65e8151fe22192bb43dfe1540855136f0fa8e8cc3f9e4ed88d6a02a8e"},"original_log_receipt":{"git_blob":"999c490d594ccf6bc985dff00d62c6da84752a4d","bytes":733,"sha256":"24aa4a902df0f58ee6b8a5ab21ae0166473df74207ac7a789fd10f8a13ccbbf8"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifScalarMinimumStockReset","source":{"git_blob":"4286866b144b40aa3a6bee4e8eaff28c57918ef8","bytes":31331,"sha256":"585e2723860ca91a1ac443511a2e029199d947cbc84c54882bf59073a84b38c8"},"driver":{"git_blob":"12595008b0a4c6cea6c1428755853e732e381ae4","bytes":1297,"sha256":"e610c6414245cf794300702f3c012e2768178272816ef035072b13c091ad3e0e"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":1,"module":"P196.OriginalMotifScalarMinimumStockNormalization","source":{"git_blob":"09508d9cef59830f9196bf6f8c7c64751864ef4d","bytes":25667,"sha256":"4cd4ed0acaf28f58c55e45abe9f893ef43908ee0f72150f990904bdb4c08528d"},"driver":{"git_blob":"64349b32767ffb20ce0e9b8b22f01a816cf3bbe7","bytes":1961,"sha256":"c15796490d351bc63aa3975fcd9740e1de763e7d1e11505a0296eb79924b71f7"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":2,"module":"P196.OriginalMotifNinePrefixBoundary","source":{"git_blob":"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77","bytes":27476,"sha256":"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785"},"driver":{"git_blob":"1680fa3ed904240485361266e533235039d42efa","bytes":1733,"sha256":"15ba38a3e6e77d4a9a738aceae2fded7ef2d6333b35830933c5454b25a878427"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":3,"module":"P196.OriginalMotifNineCapWindow","source":{"git_blob":"79471d27c1ffc183b5772b119012d9e4a9804da4","bytes":14008,"sha256":"472cb29299ae1df2f1a7482acbe478ebb10f039ef9282692acde1738d15fa570"},"driver":{"git_blob":"de0ee556bc9794630d1d913fd41e5defd6613968","bytes":3016,"sha256":"07f78679612ae1c44f809b769758366332b2c0532c5f352b213d3919b4d057d7"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":4,"module":"P196.OriginalMotifScalarNonresetAnchor","source":{"git_blob":"c102939a922236f76aabd3906d6cb5fc5ded2a79","bytes":18045,"sha256":"a4e25137adfc0e60f9cafcf345881e25e423c472cf63c1342b386361e9e356ab"},"driver":{"git_blob":"62dc05489af977ca20ebc46eb8dd8e8e0845c3bb","bytes":1409,"sha256":"4f3b3bd2de3b181de1a4577d8f55a02547f603c81a0ef0b2e7a4272cc9c51df8"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":5,"module":"P196.OriginalMotifScalarTwoPrefixObstruction","source":{"git_blob":"86dda912dbaba1bce65862cd6bda4451515cbeef","bytes":16554,"sha256":"574ab8c83ae252c58ce6e522fc2ccbb8b76a64b7c11391a9e92cc840c7df939c"},"driver":{"git_blob":"f59eae67552280e69e6b06cd8b05cde0f940b557","bytes":1420,"sha256":"3006da05a2f3349cd8b74d7e673631cf2cbfa77aeef55e63dff1c22bb177df76"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":6,"module":"P196.OriginalMotifNineCapWindowReset","source":{"git_blob":"f4d077dc7ea489a214806c4676fa45fba50aa056","bytes":5478,"sha256":"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c"},"driver":{"git_blob":"3cc5ba1db506ae8611c8ca8be92620385214a702","bytes":2367,"sha256":"4c6fc0e6dff4f19756cb823cab7eda97dec3cdb97f48773b907cfdd30afbbf40"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":7,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"9865c99f75564f125363d54e661603fefaa32609","bytes":25108,"sha256":"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224"},"driver":{"git_blob":"1bf8474db2c9ea86f59fe992d0fcc6e38d21a708","bytes":2034,"sha256":"b733171daad13bf37c9b38554ab278812f5711ee13b3933362af7ad1b3986761"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":8,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"cbab3518f902009c8cbea692bb6b93ccce4345a1","bytes":9868,"sha256":"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c"},"driver":{"git_blob":"933148ff42615f5e85a187e726544cbb8db2ec9c","bytes":2165,"sha256":"ae807693b22444cb0100f83e2fcb9f47856904f13ba1819deb405e746beb682f"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false}],"counts":{"selected_sources":9,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"proven_unentered_sources":9,"unresolved_sources":0,"provider_restore_invocations":0,"runtime_install_invocations":0},"unchanged_authority":{"providers":{"git_blob":"c440817a18a48edc104b80ad1e46a1a5bb7876d4","bytes":922424,"sha256":"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726"},"current":{"git_blob":"8d49f36a94befa61ec1b9ee963a1f650aff904fb","bytes":57393,"sha256":"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b"},"ratification":{"git_blob":"f2335638e6efdea803cab5cdc39f8da62b1a8e40","bytes":24306,"sha256":"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d"}},"execution":{"publisher_invocations":1,"actual_native_job_activations":1,"controller_successful_execution":0,"source":0,"type":0,"provider":0,"runtime":0,"original_job_log_requests":1,"observer_invocations":0,"adopter_invocations":0,"prior_source_replays":0},"closed_routes":["native35 publisher","native35 original job log","native35 actual run"],"uninvoked_observer_preparation":{"source":{"git_blob":"2b0fb462a2ba48af39ee18f03cc39beeead94dea","bytes":29366,"sha256":"b26d5f04abc7acc11411b600bb267d989d8b5477d3ad8fd5cad5f6916852c3c1"},"plan":{"git_blob":"875299a3683815a3dda9e26a2a03e71e0b98e670","bytes":500823,"sha256":"bf8581aefa8be9508b0a28337027cb9b1840e59166e30783ed086306eedf0065"},"API":{"git_blob":"36de687c179f9b1e9db0a308208e7a6855243822","bytes":5264,"sha256":"aca70a9f0a4318b9f28861b89e73bfd059a84ca1619549ccbbe11ebc6ba96b71"},"map":{"git_blob":"f0441fd81bdba205ccdeaa034bb6f39181ab784c","bytes":4022,"sha256":"05673af7e38472a992bf6c2322a27746dd7aab5f4fd35663d18e7ce3abc4ea7f"},"append":{"git_blob":"f9fac1f863b6bce3da0a9e756192f3930135f775","bytes":1204,"sha256":"a63700eb1eafb82f2431834446b70e4dae6cc2bfdf44d98fc645080ade294c40"},"status":"STATIC_UNBOUND_UNINVOKED"},"qualification":"All nine exact source identities remain fresh. Same source/type data may enter a separately reviewed repaired successor, with measured controller quote repair and original35 failure retained. This record changes neither actual195 providers nor current1130.","original196":"OPEN","unrestricted_all_N_DFA":"OPEN","findings":[]},"new_adoption_created":false,"observer_invoked":false,"adopter_invoked":false},"prior_native36_zero_entry_history":{"closure":{"git_blob":"2c45c2371ca4edc636744b5061ccd5b1e0d7cba4","bytes":12697,"sha256":"d6860e339a326f2c2f7d2a0abb26097fb6602b2f36cfeaa1c6be200eae830d90"},"history":{"schema":"P196_NATIVE36_ROOT_ZERO_ENTRY_CLOSURE_V1","status":"ROOT_CLOSED_ORIGINAL_INPUT_VALIDATION_FAILURE_ZERO_SOURCE_ENTRY","origin":{"run_id":53255552287,"job_id":164922483606,"head":"ad7efccacf3db3fcf4703e0203d4e2b65eaad4f2","stage":"774bb783bda9613c1aa33c860c489ea584baaa11","attempt":1,"run_number":1},"controller":{"git_blob":"5777c99887759199a13e8719143af0bec197bce7","bytes":619345,"sha256":"95c23ed9cb8b3436c43d9e0b147d29d18a01e648d7d6f1c2a2471c0733d58fc8"},"manifest":{"git_blob":"ac905541e82e3de66b5da22e2ff3c345ecdd8b98","bytes":171064,"sha256":"de866295cbbb3f13457827c0b05017b793e3e7d4a7e860f1bfc176c4199d1d65"},"workflow":{"git_blob":"12ae7a531392488ac8cf02d4f38a9be41bf76e61","bytes":3114,"sha256":"0c573b2d6087d61f62971d0fba00a4e3110eb7ab41395ae119990a34bd3cd9a8"},"publisher_entry":{"git_blob":"102f75e4eff5cc06982dd204d34e587e412f6c43","bytes":1815,"sha256":"8fb383ce47ce9ac923d53e7d44706f3d0380a362df3555c043393480b8d3c7c0"},"publisher_result":{"git_blob":"ff3bb19324a2b75a734531a41d11ab98e5f718ab","bytes":349,"sha256":"6afcbdce85c5714e7db10b1ec45cd22bbcf4cf6cf0480c8404517765c39ec726"},"publisher_receipt":{"git_blob":"e4cc235d73599bafa9c8501c479abde3ee57e4e1","bytes":789,"sha256":"4afef99a2b0e8bc7562b32d3b462127a9b8eb03b932b5b78b32b3dc2154f1df4"},"activation":{"bytes":1247,"git_blob":"215d5d159bc6f15dbd217d413d0ba4abae06967f","sha256":"540be3f4da9882d8ccc30ad5beb4876d6973d70646c4567591410ec04c8e3629"},"Root_peer":{"git_blob":"455507769e38f08668d5eb48e7fc90e689fdf10f","bytes":3351,"sha256":"53759f24ae51b788fe9a60c15a839d02b862481262820c0590a68d820b29ad82"},"Root_release":{"git_blob":"c338e38056eed3251771dfc9dd4161a6b40cfd81","bytes":2761,"sha256":"14bc37a39cf5f0863c71465432829c5d4ebeb214e120d53a62774ece4ba28552"},"stage_checkpoint":{"commit":"774bb783bda9613c1aa33c860c489ea584baaa11","tree":"e250c9d511ce732a1f2ec9bada8e4f0d0c64c72b","parent":"b4cc7ee9ff554f74e436a529a2e45ff4e0597bd9","paths":90,"attempt":1},"stage_readback":{"git_blob":"192117ba9add27b42f1f0b01bafe9085cce86375","bytes":16939,"sha256":"51abf3d32d51f1eca168362d823b2f92f444e1257b302888af096699c63b9234"},"original_log":{"git_blob":"a50250be472cc07c1689d0cd02773f33553deefa","bytes":9674,"sha256":"de91e0be9b6381419c54f666f443b75a94c6b790ff2b8d03a4c28950092d8d3e"},"original_log_entry":{"git_blob":"3ec77744d83e22d8415d71a391f61f86198f9eb3","bytes":302,"sha256":"c7f6d7f226a60720c3f886bbe134183714006454ee2021880c732e973431839a"},"original_log_receipt":{"git_blob":"20f7fb8691081838be1b4dfe48d0c5cdc581f617","bytes":733,"sha256":"81ea78c9a99f120d467f9ba1b66c6931e1d66f639d9d1515906e9632542049cf"},"original_result":{"git_blob":"8825d117f21d7088c04cb40275524dfe46e3fe09","bytes":1107,"sha256":"a56bf8656e165090d6e96f197f7128670bf5dbe62d7580217db492f45102484b"},"original_inventory":{"git_blob":"d9f71c9bd6146ebcbb8a0ccde7c5610d731c47e2","bytes":1214,"sha256":"f1d41deee6c37e87b75b19b779960df0d181928dba55829d1c63b5fcdea7b1d1"},"raw_tree":"7c38a0a055f6719d99fcb193d687232de7098ef1","original_members":[{"path":"ACTIVATE.json","pin":{"git_blob":"c00c1e363e4a278120fed364b272b2b9e17d0d74","bytes":1247,"sha256":"0b445ae823ab3017fd5f0c8492ca7ee6da1ade8c79f6a98c259e93b098499206"}},{"path":"ACTIVATION_CUSTODY.json","pin":{"git_blob":"65c0cdbd07425fea78bc6b98861c46627337041c","bytes":1306,"sha256":"c6083da116e9c26e0fdb2528434fa24a1c6795fc24ab663da6704f5bb8a4e4ee"}},{"path":"CONTROLLER_FAILURE.json","pin":{"git_blob":"3488976f8e31e271241ceb32a53b76ed18705d2b","bytes":3394,"sha256":"304d4161d7f0be8c014bfcfbe90c32fc8b202309d5d2f15a00dcf252c6dd234e"}}],"member_readback":{"git_blob":"af6d032978bf3668394a8dfcb45d50000acb187f","bytes":2285,"sha256":"e11b91f187b7918b0cf0337c5a8c0040d5ae979d584f9d9eb8a6a528cd6d17dc"},"original_failure":{"git_blob":"3488976f8e31e271241ceb32a53b76ed18705d2b","bytes":3394,"sha256":"304d4161d7f0be8c014bfcfbe90c32fc8b202309d5d2f15a00dcf252c6dd234e"},"failure_classification":{"stage":"validate_inputs","message":"Exact one completed valid current observation; genuine whole current-byte candidate partition","consumed_markers":[],"source_vs_result_binding":{"manifest_field":"baseline.native34_observer","actual":{"git_blob":"4c46e3265afcf10e7d2c76f8a5bb8385cf2ba326","bytes":89131,"sha256":"41c468f0b67332ca60a7e734e2f9228b22cf1f49e7ed7e41056f97c4a07ec22f"},"required_source_git_blob":"757c039a5c77f2fa96421f462982375c402f8d4f"},"call_order":"validation failed before write preflight, restore_qualified, install_runtime, source loop, or type audit; CURRENT_MANIFEST assignment is last in validate_inputs and was not reached"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifScalarMinimumStockReset","source":{"git_blob":"4286866b144b40aa3a6bee4e8eaff28c57918ef8","bytes":31331,"sha256":"585e2723860ca91a1ac443511a2e029199d947cbc84c54882bf59073a84b38c8"},"driver":{"git_blob":"12595008b0a4c6cea6c1428755853e732e381ae4","bytes":1297,"sha256":"e610c6414245cf794300702f3c012e2768178272816ef035072b13c091ad3e0e"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":1,"module":"P196.OriginalMotifScalarMinimumStockNormalization","source":{"git_blob":"09508d9cef59830f9196bf6f8c7c64751864ef4d","bytes":25667,"sha256":"4cd4ed0acaf28f58c55e45abe9f893ef43908ee0f72150f990904bdb4c08528d"},"driver":{"git_blob":"64349b32767ffb20ce0e9b8b22f01a816cf3bbe7","bytes":1961,"sha256":"c15796490d351bc63aa3975fcd9740e1de763e7d1e11505a0296eb79924b71f7"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":2,"module":"P196.OriginalMotifNinePrefixBoundary","source":{"git_blob":"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77","bytes":27476,"sha256":"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785"},"driver":{"git_blob":"1680fa3ed904240485361266e533235039d42efa","bytes":1733,"sha256":"15ba38a3e6e77d4a9a738aceae2fded7ef2d6333b35830933c5454b25a878427"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":3,"module":"P196.OriginalMotifNineCapWindow","source":{"git_blob":"79471d27c1ffc183b5772b119012d9e4a9804da4","bytes":14008,"sha256":"472cb29299ae1df2f1a7482acbe478ebb10f039ef9282692acde1738d15fa570"},"driver":{"git_blob":"de0ee556bc9794630d1d913fd41e5defd6613968","bytes":3016,"sha256":"07f78679612ae1c44f809b769758366332b2c0532c5f352b213d3919b4d057d7"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":4,"module":"P196.OriginalMotifScalarNonresetAnchor","source":{"git_blob":"c102939a922236f76aabd3906d6cb5fc5ded2a79","bytes":18045,"sha256":"a4e25137adfc0e60f9cafcf345881e25e423c472cf63c1342b386361e9e356ab"},"driver":{"git_blob":"62dc05489af977ca20ebc46eb8dd8e8e0845c3bb","bytes":1409,"sha256":"4f3b3bd2de3b181de1a4577d8f55a02547f603c81a0ef0b2e7a4272cc9c51df8"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":5,"module":"P196.OriginalMotifScalarTwoPrefixObstruction","source":{"git_blob":"86dda912dbaba1bce65862cd6bda4451515cbeef","bytes":16554,"sha256":"574ab8c83ae252c58ce6e522fc2ccbb8b76a64b7c11391a9e92cc840c7df939c"},"driver":{"git_blob":"f59eae67552280e69e6b06cd8b05cde0f940b557","bytes":1420,"sha256":"3006da05a2f3349cd8b74d7e673631cf2cbfa77aeef55e63dff1c22bb177df76"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":6,"module":"P196.OriginalMotifNineCapWindowReset","source":{"git_blob":"f4d077dc7ea489a214806c4676fa45fba50aa056","bytes":5478,"sha256":"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c"},"driver":{"git_blob":"3cc5ba1db506ae8611c8ca8be92620385214a702","bytes":2367,"sha256":"4c6fc0e6dff4f19756cb823cab7eda97dec3cdb97f48773b907cfdd30afbbf40"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":7,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"9865c99f75564f125363d54e661603fefaa32609","bytes":25108,"sha256":"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224"},"driver":{"git_blob":"1bf8474db2c9ea86f59fe992d0fcc6e38d21a708","bytes":2034,"sha256":"b733171daad13bf37c9b38554ab278812f5711ee13b3933362af7ad1b3986761"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":8,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"cbab3518f902009c8cbea692bb6b93ccce4345a1","bytes":9868,"sha256":"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c"},"driver":{"git_blob":"933148ff42615f5e85a187e726544cbb8db2ec9c","bytes":2165,"sha256":"ae807693b22444cb0100f83e2fcb9f47856904f13ba1819deb405e746beb682f"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false}],"counts":{"selected_sources":9,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"proven_unentered_sources":9,"unresolved_sources":0,"provider_restore_invocations":0,"runtime_install_invocations":0},"unchanged_authority":{"providers":{"git_blob":"c440817a18a48edc104b80ad1e46a1a5bb7876d4","bytes":922424,"sha256":"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726"},"current":{"git_blob":"8d49f36a94befa61ec1b9ee963a1f650aff904fb","bytes":57393,"sha256":"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b"},"ratification":{"git_blob":"f2335638e6efdea803cab5cdc39f8da62b1a8e40","bytes":24306,"sha256":"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d"}},"execution":{"publisher_invocations":1,"actual_native_job_activations":1,"controller_invocations":1,"controller_successful_execution":0,"source":0,"type":0,"provider":0,"runtime":0,"original_job_log_requests":1,"observer_invocations":0,"adopter_invocations":0,"prior_source_replays":0},"closed_routes":["native36 publisher","native36 original job log","native36 actual run"],"uninvoked_observer_preparation":{"source_git_blob":"cc022362147c273851ade5555aae2abc5d8638a7","plan_git_blob":"5181a5e0ed980d3ca53df5015e9661d3a075106c","status":"STATIC_UNBOUND_UNINVOKED"},"qualification":"All nine exact source identities remain fresh. Same source/type data may enter a separately reviewed repaired successor after real data-only evaluation of the complete validate_inputs body. The original36 three members, result, inventory and log remain literal. No normal batch observer or adopter is invoked because no source or type process entered. Actual195/current1130 unchanged.","original196":"OPEN","unrestricted_all_N_DFA":"OPEN","findings":[]},"new_adoption_created":false,"observer_invoked":false,"adopter_invoked":false},"historical_native34_input":{"git_blob":"2ee00e5300135040b2f7e857eebf4f8a83f4ae94","bytes":4086092,"sha256":"ca8008c83d8919b506ec3770fec60d5c88929244d2efc000eec1838976e880c5"},"historical_native34_source":{"git_blob":"4f3f01d1ef4a4c5c62c18330d0371207e8f8c7ea","bytes":160985,"sha256":"4e5fd802f8bc1cdefa82219bc1aad3313b6c09b21665f83e931457dbcbef02e4"},"historical_native34_receipt":{"git_blob":"a83c4d29f26b72781e37697b39f4a6bd774fb3de","bytes":2044,"sha256":"c423dead7da41d8b2f0ed3a0a2ec57e44004aca654a5c12df90080f236d9144b"},"historical_native34_result":{"git_blob":"1bde0f1e2b545fd26981f99394c5350dac6fc4bf","bytes":2424651,"sha256":"4d4f9290370270800ca584c2befb081d2301ab3ba49a5850183c12bfe5db77dc"},"historical_native34_entry":{"git_blob":"31eb648892d48e23111a5747ca747c3cbe8ea97e","bytes":1486,"sha256":"835b0f2d94cafc3151195a7e2f4936e94125288effce9ab9f86e814120015eae"},"historical_native34_peer":{"git_blob":"5700dee5ec3ecdbc5e3e2b704386dc7d2e0f898d","bytes":2098,"sha256":"48d9f2ecc9631a9ab4cabd9d9aad40a02317e0d64fa2470903868c10a0d526d4"},"actual_companion_checkpoint":{"commit":"fe15edc527a2358adcc9623db65f8dc9321ebd29","tree":"3724492416101d79675c896ff1a68231c3020b85","parent":"aec2487ea2cd795f99a2a3f732d585a526a99e96","paths":31},"actual_complete_validation_preflight":{"checker":{"git_blob":"cbd0f1c58c71b97e13e8d4a8d19f40d5b94d993b","bytes":22330,"sha256":"d08689aab8a409a84d65bc1f255a533b451a0740a05ae7094c367963b94ec3ef"},"input":{"git_blob":"76513df1836aa49ff17f421c835affbe7accc662","bytes":74202,"sha256":"0e921fc9647854fb85d7d82bcbd756f7a06790400712e35955ecb1ea57747ae3"},"result":{"git_blob":"2838766360ad1ede180db236a68a1b2017bb4d58","bytes":672655,"sha256":"a22476a906c7b72310328a84da5f9d80205661efc9076da296bebab4f983e8d8"},"receipt":{"git_blob":"94643af7806fcdd6fc34b3e714891f7baf90ec9a","bytes":4052,"sha256":"201ad1e99b9e2a1bf5b5a9899c166944f8203755ca259d739e5b8fefdacce0aa"},"envelope":{"git_blob":"87d00a9919147dc2043895d040df8b1fbe73b01d","bytes":1604,"sha256":"06b981d2f6f7b8362c9333075861c47517328d509b9048a15781caecc7c19f59"},"status":"PASS_EXACT_OLD_FAILURE_AND_COMPLETE_CORRECTED_VALIDATION","documents":249,"bytes":29251400,"actual_helper_invocations":1,"extracted_validate_inputs_invocations":3,"original_gate_log_requests":1,"old_failure_retained":true,"final_predicate_sites":283,"final_require_evaluations":1883,"failed_or_unvisited_sites":0,"network_adapter_calls":0,"controller_main_invocations":0,"Lean_invocations":0,"provider_restores":0,"runtime_installs":0,"not_the_current_native_origin":true,"gate_route":"CLOSED_NO_REENTRY"},"actual_syntax_preflight":{"qualification":{"git_blob":"87f12c4b1bdc6dbd2d0b8b51419d5c023f4c7564","bytes":3824,"sha256":"6ba3cb6acc5cc57dd0d7091fc0dcca8ec6b0da942b95b24700e535c0cad80033"},"result":{"git_blob":"dc6d2b5df529bbcae61f3848a2f4388caa4f52ac","bytes":6482,"sha256":"0d8f104f69e6997b91895525d763727fd1cfd5e367d61bd23fd360d756b34ea3"},"receipt":{"git_blob":"f80a1aa9b1af847b1c04ce46932e455ae86a8541","bytes":1166,"sha256":"968ae284b1c221183ef8a59fca9ba87d4144967eaa34c9507e403211e3b3b431"},"comparisons":38,"subject_module_executions":0,"Lean_invocations":0,"not_the_current_native_origin":true}};
function verifyRetainedNative37History(input){
  const B=NATIVE37_ADOPTION_BINDINGS;
  const require=(ok,label)=>{if(!ok)throw Error("Native37 adoption input: "+label);};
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
  require(input&&input.schema==="P196_FINITE196_NATIVE37_ADOPTION_BUILDER_INPUT_V1","exact input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete documents");
  const plan=read(D.plan,"plan",B.plan);
  const prior=read(D.prior_providers,"prior195",B.prior_providers);
  const ledger=read(D.prior_consumption,"prior1130",B.prior_consumption);
  const priorAdoption=read(D.prior_adoption,"prior Native34 complete adoption",B.prior_adoption);
  const obs=read(D.observation,"Root actual observation",B.actual_evidence.observation);
  const observedInput=read(D.observer_input,"Root actual observer input",B.actual_evidence.observer_input);
  const rawReadback=read(D.member_readback,"complete current-member readback",B.actual_evidence.member_readback);
  const initialReadback=read(D.initial_member_readback,"initial whole-text/tree readback",B.actual_evidence.initial_member_readback);
  const rb={...rawReadback,members:initialReadback.checks.map(r=>({path:r.path,pin:r.pin,matched:r.tree_match===true&&(r.text_readback===true||rawReadback.binary_checks.some(b=>b.path===r.path&&b.matched===true&&equal(b.expected,r.pin)&&equal(b.actual,r.pin)))})),file_count:rawReadback.total_members,physical_checkpoint:rawReadback.commit};
  const physicalReadback=read(D.physical_stage_readback,"physical original-member placement readback",B.actual_evidence.physical_stage_readback);
  const observerReceipt=read(D.observer_receipt,"Root actual observer receipt",B.actual_evidence.observer_receipt);
  const retainedInput=read(D.historical_native34_input,"whole actual Native34 data-adopter input",B.historical_native34_input);
  verifyRetainedNative34History(retainedInput);
  const retainedD=retainedInput.documents;
  const retained192=read(retainedD.prior_providers,"retained actual192",plan.baseline.actual192);
  const retained1125=read(retainedD.prior_consumption,"retained current1125",plan.baseline.current1125);
  const ratification34=read(D.prior_ratification,"actual Native34 Root ratification",B.prior_native34_ratification);
  const receipt34=read(D.prior_adopter_receipt,"actual Native34 data-adopter receipt",B.historical_native34_receipt);
  const entry34=read(D.prior_adopter_entry,"actual Native34 data-adopter entry",B.historical_native34_entry);
  const result34=read(D.prior_adopter_result,"retained completed Native34 data result",B.historical_native34_result);
  exact([ratification34.schema,ratification34.status],["P196_NATIVE34_ROOT_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS"],"actual195 Root ratification schema");
  exact(ratification34.actual_authority,{providers:B.prior_providers,current:B.prior_consumption,adoption:B.prior_adoption},"exact current195 authority");
  exact(ratification34.prior_authority,{providers:plan.baseline.actual192,current:plan.baseline.current1125,adoption:plan.baseline.native32_adoption,ratification:plan.baseline.native32_ratification},"all retained192 authority pins");
  exact(ratification34.counts,{prior_providers:192,admitted:3,providers:195,entered:5,rejected:2,uninvoked:0,unresolved:0,no_source_entry:0,exclusions:1130,new_public_types:7,new_ordered_audits:7,object_bytes:105690600},"actual Native34 complete mixed partition");
  exact(ratification34.execution,{publisher:1,native:1,source:5,imported_type:3,original_job_log:1,observer_invocations:1,observer_completions:1,valid_observations:1,data_adopter:1},"actual Native34 exact execution accounting");
  exact([ratification34.original196,ratification34.unrestricted_all_N_DFA],["OPEN","OPEN"],"no enlarged global mathematical claim");
  exact(ratification34.historical_native33_zero_entry,B.prior_native33_zero_entry_history.closure,"Native33 remains separate zero entry");
  exact(ratification34.adopter,{source:B.historical_native34_source,Root_peer:B.historical_native34_peer,entry:B.historical_native34_entry,result:B.historical_native34_result,receipt:B.historical_native34_receipt},"actual34 exact data-adopter chain");
  exact(ratification34.observer,{source:NATIVE34_ADOPTION_BINDINGS.observer,plan:NATIVE34_ADOPTION_BINDINGS.plan,Root_peer:NATIVE34_ADOPTION_BINDINGS.observer_peer,entry:NATIVE34_ADOPTION_BINDINGS.actual_evidence.observer_entry,result:NATIVE34_ADOPTION_BINDINGS.actual_evidence.observation,receipt:NATIVE34_ADOPTION_BINDINGS.actual_evidence.observer_receipt},"prior observer source and result remain distinct exact identities");
  exact([priorAdoption.observer,priorAdoption.observer_plan,priorAdoption.observer_result,priorAdoption.observer_input,priorAdoption.observer_peer],[ratification34.observer.source,ratification34.observer.plan,ratification34.observer.result,retainedD.observer_input.pin,ratification34.observer.Root_peer],"retained adopted observer subject/result/input");
  exact([receipt34.schema,receipt34.status,receipt34.actual_adopter_invocations,receipt34.completed_adopter_invocations],["P196_NATIVE34_ACTUAL_ADOPTER_RECEIPT_V1","DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",1,1],"actual34 one complete data adoption");
  exact([receipt34.source,receipt34.input,receipt34.entry,receipt34.result,receipt34.Root_peer],[B.historical_native34_source,B.historical_native34_input,B.historical_native34_entry,B.historical_native34_result,B.historical_native34_peer],"literal actual34 data invocation identities");
  exact(receipt34.documents,{adoption:B.prior_adoption,current:B.prior_consumption,providers:B.prior_providers},"completed actual34 output pins");
  exact([receipt34.actual_native_or_observer_invocations,receipt34.actual_original_endpoint_requests],[0,0],"actual34 data builder did not replay proof or original evidence");
  exact([entry34.schema,entry34.status,entry34.source,entry34.input,entry34.Root_peer],["P196_NATIVE34_ACTUAL_ADOPTER_ENTRY_V1","ENTERING_REVIEWED_DATA_ADOPTER_ONCE",B.historical_native34_source,B.historical_native34_input,B.historical_native34_peer],"exact prior data entry");
  exact([entry34.actual_observation,entry34.prior_providers,entry34.prior_current,entry34.native_invocations_authorized,entry34.original_endpoint_requests_authorized],[NATIVE34_ADOPTION_BINDINGS.actual_evidence.observation,plan.baseline.actual192,plan.baseline.current1125,0,0],"prior entry bound actual observation and read-only boundary");
  exact([result34.schema,result34.status],["P196_FINITE196_NATIVE34_ADOPTION_BUILDER_RESULT_V1","DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION"],"exact completed prior data-result schema");
  exact(read(result34.documents.providers,"saved actual195 output",B.prior_providers),prior,"whole actual195 result retained");
  exact(read(result34.documents.current,"saved current1130 output",B.prior_consumption),ledger,"whole current1130 result retained");
  exact(read(result34.documents.adoption,"saved adoption34 output",B.prior_adoption),priorAdoption,"whole adoption34 result retained");
  exact(prior.providers.slice(0,192),retained192.providers,"all first192 complete provider rows literal");
  exact(prior.providers.slice(192),priorAdoption.source_and_type_admissions,"only exact three actual34 source/type rows appended");
  exact(priorAdoption.source_and_type_admissions,ratification34.admitted,"Root ratification actual complete admission rows");
  exact(priorAdoption.rejected_sources,ratification34.rejected,"exact rejected actual34 rows retained");
  exact([priorAdoption.consumed.length,priorAdoption.uninvoked.length,priorAdoption.unresolved_sources.length,priorAdoption.no_source_entry.length],[5,0,0,0],"actual34 exact dispositions");
  exact(ledger.excluded_source_ids,[...new Set([...retained1125.excluded_source_ids,...priorAdoption.consumed.map(r=>r.source.git_blob)])].sort(),"actual1130 is only exact consumed union");
  exact(prior.binary_full_readback,{prior192:retained192.binary_full_readback,native34:priorAdoption.binary_full_readback},"literal outer prior192/native34 binary custody");
  for(const key of Object.keys(NATIVE34_ADOPTION_BINDINGS).filter(k=>k.startsWith("prior_native")&&Object.prototype.hasOwnProperty.call(priorAdoption,k)))exact(priorAdoption[key],NATIVE34_ADOPTION_BINDINGS[key],"retained complete historical predicate field "+key);
  exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate prior adoption");
  exact(plan.prior_actual_authority.ratification,B.prior_native34_ratification,"plan immediate Root ratification");
  exact(plan.prior_actual_authority.native34_observer_execution,B.prior_native34_observer_execution,"plan prior34 one valid observer");
  exact(plan.prior_actual_authority.native34_data_adopter_history,B.prior_native34_data_adopter_history,"plan prior34 one data result");
  exact(plan.prior_actual_authority.native34_publication_history,B.prior_native34_publication_history,"plan prior34 publication history");
  exact(priorAdoption.current_native34_publication_history,B.prior_native34_publication_history,"literal prior34 publication history");
  for(const n of [35,36]){
    const history=B["prior_native"+n+"_zero_entry_history"],zero=read(D["zero"+n],"closed Native"+n+" zero-entry history",history.closure);
    exact(plan.prior_actual_authority["native"+n+"_zero_entry_history"],history,"whole retained zero-entry history "+n);
    exact([history.new_adoption_created,history.observer_invoked,history.adopter_invoked],[false,false,false],"no fabricated zero-entry adoption "+n);
    exact(zero.schema,"P196_NATIVE"+n+"_ROOT_ZERO_ENTRY_CLOSURE_V1","actual closed zero-entry schema "+n);
    exact(zero.status,n===35?"ROOT_CLOSED_ORIGINAL_PARSE_FAILURE_ZERO_SOURCE_ENTRY":"ROOT_CLOSED_ORIGINAL_INPUT_VALIDATION_FAILURE_ZERO_SOURCE_ENTRY","actual cause remains distinct "+n);
    exact(zero.unchanged_authority,{providers:B.prior_providers,current:B.prior_consumption,ratification:B.prior_native34_ratification},"zero-entry leaves actual195 unchanged "+n);
    exact([zero.counts.selected_sources,zero.counts.consumed_sources,zero.counts.admitted_sources,zero.counts.proven_unentered_sources,zero.counts.unresolved_sources],[9,0,0,9,0],"all nine unchanged sources unentered "+n);
    exact([zero.execution.source,zero.execution.type,zero.execution.provider,zero.execution.runtime,zero.execution.observer_invocations,zero.execution.adopter_invocations,zero.execution.prior_source_replays],[0,0,0,0,0,0,0],"zero proof/runtime/adopter entry "+n);
    exact(zero.source_dispositions.map(r=>[r.index,r.module,r.source,r.driver,r.consumed]),plan.targets.map(t=>[t.index,t.module,t.source,t.public_type_audit.source,false]),"same exact untouched nine source/driver tuples "+n);
  }
  exact(plan.complete_validation_preflight,B.actual_complete_validation_preflight,"separate actual complete-Python preflight retained");
  exact(plan.syntax_only_preflight,B.actual_syntax_preflight,"separate actual syntax preflight retained");
  const gateReceipt=read(D.complete_validation_receipt,"closed actual complete validation receipt",B.actual_complete_validation_preflight.receipt);
  const gateResult=read(D.complete_validation_result,"whole actual complete validation result",B.actual_complete_validation_preflight.result);
  exact([gateReceipt.schema,gateReceipt.status,gateReceipt.findings],["P196_ROOT_NATIVE37_FULL_VALIDATION_RECEIPT_V1","CLOSED_ACTUAL_THREE_CASE_PYTHON_VALIDATION_PASS",[]],"actual isolated data gate closure");
  exact([gateReceipt.checker,gateReceipt.input,gateReceipt.original_result],[B.actual_complete_validation_preflight.checker,B.actual_complete_validation_preflight.input,D.complete_validation_result.pin],"actual isolated gate immutable input/result");
  exact([gateReceipt.actual_helper_invocations,gateReceipt.complete_original_log_requests,gateReceipt.extracted_validate_inputs_invocations,gateReceipt.native37_activations,gateReceipt.Lean_invocations,gateReceipt.provider_restores,gateReceipt.runtime_installs],[1,1,3,0,0,0,0],"isolated gate counts do not become original native counts");
  exact([gateResult.documents_whole_read,gateResult.document_bytes,gateResult.findings],[249,29251400,[]],"all pinned data-only preflight payloads verified");
  exact(gateResult.cases.map(r=>[r.name,r.actual_outcome,r.matches_expected,r.require_evaluations,r.validate_inputs_predicate_sites.length,r.validate_inputs_unvisited_require_sites.length]),[["original_native36_failure","RAISED",true,1416,275,29],["minimal_native36_source_binding_repair","RETURNED",true,1816,275,0],["fresh_native37_full_validation","RETURNED",true,1883,283,0]],"original failure and all corrected/current Python predicates preserved");
  exact(plan.counts,B.expected_counts,"frozen selected counts");
  exact(plan.historical_native11_pre_entry,B.historical_native11_pre_entry,"closed Native11 history only; no admission or consumption");
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy195 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"fixed original origin");
  exact([prior.schema,ledger.schema,priorAdoption.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption],"unchanged baseline schemas");
  exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[195,195,105690600],"actual195 baseline");
  exact(prior.adoption,B.prior_adoption,"baseline original adoption");
  exact(prior.current1130,B.prior_consumption,"baseline consumption authority");
  exact(plan.baseline.actual195,B.prior_providers,"plan baseline195");
  exact(plan.baseline.current1130,B.prior_consumption,"plan baseline1130");
  exact(plan.baseline.native34_adoption,B.prior_adoption,"plan current Native32 admission");
  exact(prior.retained_actual192,plan.baseline.actual192,"literal retained actual192 authority");
  exact(priorAdoption.prior_actual192,prior.retained_actual192,"prior adoption retained actual192");
  exact(plan.baseline.held_base_safety_adoption,B.prior_held_base_safety_adoption,"plan separate held BaseSafety admission");
  exact(priorAdoption.prior_held_base_safety_adoption,B.prior_held_base_safety_adoption,"prior Native24 retained held admission");
  exact(plan.baseline.native12_adoption,B.prior_native12_adoption,"plan retained Native12 authority");
  exact(priorAdoption.prior_native12_adoption,B.prior_native12_adoption,"prior Native24 retained Native12 authority");
  exact(plan.held_base_safety_actual_authority.adoption,B.prior_held_base_safety_adoption,"exact separately qualified source and corrected-type origin");
  exact(plan.held_base_safety_actual_authority.source_consumption_delta,0,"held qualification consumes no additional source");
  require(Array.isArray(ledger.excluded_source_ids)&&ledger.count===1130&&ledger.excluded_source_ids.length===1130&&new Set(ledger.excluded_source_ids).size===1130,"exact unique prior consumption");
  require(Array.isArray(prior.providers)&&new Set(prior.providers.map(r=>r.module)).size===195,"unique prior modules");
  exact(prior.providers.reduce((n,r)=>n+r.object.bytes,0),105690600,"prior object total");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact observed input schema");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){
    const d=observedInput.documents[name];native[name]=read(d,"native "+name);refs[name]=d.pin;
  }
  exact(obs.schema,"P196_FINITE196_NATIVE37_OBSERVATION_V1","observation schema");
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
  exact([custody.schema,custody.status,custody.run_id,custody.job_id,custody.head],["P196_FINITE196_NATIVE37_ROOT_CUSTODY_V1","ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE",B.origin.run_id,B.origin.job_id,B.origin.head],"Root current custody");
  for(const name of ["run","jobs","result","inventory","activation"])exact(custody.documents[name],refs[name],"Root authenticated "+name);
  require(custody.complete_current_member_access===true&&pinOK(custody.original_job_log),"complete Root byte custody");
  exact(native.result.inventory,refs.inventory,"result inventory pointer");
  exact([native.result.run_id,native.result.head],[B.origin.run_id,B.origin.head],"result origin");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE37_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"original inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"full current inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"observer read every current member");
  exact([rawReadback.schema,rawReadback.status,rawReadback.inventory],["P196_NATIVE37_COMPLETE_ORIGINAL_MEMBER_READBACK_V1","ALL_80_ORIGINAL_MEMBERS_WHOLE_BYTE_VERIFIED",refs.inventory],"exact complete current-byte readback");
  exact([rawReadback.origin,initialReadback.origin],[B.origin,B.origin],"both whole-read stages exact origin");
  exact([initialReadback.schema,initialReadback.inventory,initialReadback.raw_tree],["P196_NATIVE37_INITIAL_ORIGINAL_MEMBER_READBACK_V1",refs.inventory,inv.raw_tree],"initial whole-text/tree record");
  exact(rawReadback.text_readback,D.initial_member_readback.pin,"complete record exact initial text record");
  exact([rawReadback.total_members,rawReadback.total_bytes,rawReadback.whole_text_members,rawReadback.whole_binary_members],[inv.file_count,inv.total_bytes,74,6],"complete80 text/binary totals");
  exact([initialReadback.whole_text_members,initialReadback.binary_members_pending_physical_base64_read],[74,6],"initial pending-binary history retained");
  require(initialReadback.checks.length===inv.files.length&&new Set(initialReadback.checks.map(r=>r.path)).size===inv.files.length,"one initial record per current member");
  require(rawReadback.binary_checks.length===6&&new Set(rawReadback.binary_checks.map(r=>r.path)).size===6,"six distinct complete binary reads");
  const binaryMembers=inv.files.filter(row=>row.path.endsWith(".olean"));
  exact(rawReadback.binary_checks.map(r=>r.path).sort(),binaryMembers.map(r=>r.path).sort(),"all and only actual binary members read");
  for(const row of initialReadback.checks){
    exact(row.tree_match,true,"initial exact tree identity "+row.path);
    if(row.path.endsWith(".olean")){
      exact(row.text_readback,null,"initial binary not mislabeled as text "+row.path);
      const binary=rawReadback.binary_checks.find(r=>r.path===row.path);
      require(binary&&binary.matched===true,"complete binary verified "+row.path);
      exact([binary.expected,binary.actual],[row.pin,row.pin],"whole binary expected/actual "+row.path);
    }else exact(row.text_readback,true,"whole UTF8 text verified "+row.path);
  }
  exact([rawReadback.source_compiler_invocations_by_reader,rawReadback.type_compiler_invocations_by_reader,rawReadback.original_log_retrievals_by_reader],[0,0,0],"readback causes no proof/log replay");
  exact([custody.complete_member_readback,custody.physical_path_readback],[D.member_readback.pin,D.physical_stage_readback.pin],"Root authenticates exact readback records");
  exact(custody.documents.inventory,rawReadback.inventory,"exact inventory custody");
  exact([rawReadback.commit,custody.physical_checkpoint,inv.raw_tree],[B.actual_evidence.physical_commit,B.actual_evidence.physical_commit,B.actual_evidence.raw_tree],"exact physical original identities");
  exact([rawReadback.checkpoint_readback,rawReadback.result,rawReadback.raw_tree],[D.physical_stage_readback.pin,refs.result,inv.raw_tree],"readback result/tree/physical links");
  const companionReadback=read(D.companion_stage_readback,"physical companion readback",B.actual_evidence.companion_stage_readback);
  const physicalPaths=new Map(),companionPaths=new Map();
  for(const [record,bound,paths,label] of [[physicalReadback,B.actual_physical_checkpoint,physicalPaths,"original"],[companionReadback,B.actual_companion_checkpoint,companionPaths,"companion"]]){
    exact([record.schema,record.status,record.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"whole "+label+" placement");
    exact([record.commit,record.tree,record.parent,record.paths],[bound.commit,bound.tree,bound.parent,bound.paths],"exact "+label+" checkpoint");
    require(Array.isArray(record.checks)&&record.checks.length===record.paths,"complete "+label+" cardinality");
    for(const row of record.checks){require(typeof row.path==="string"&&!paths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched "+label+" placement");paths.set(row.path,row.sha);}
  }
  const rawPrefix=plan.checkpoint_root+"/original/",metadataPrefix=plan.checkpoint_root+"/";
  exact([rawPrefix,metadataPrefix],[B.actual_member_prefix,B.actual_metadata_prefix],"exact physical prefixes");
  exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).sort(),inv.files.map(r=>rawPrefix+r.path).sort(),"exact physical80-member prefix");
  for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"physical original "+row.path);
  const rawTree=read(D.raw_tree_metadata,"complete original tree metadata",B.actual_evidence.raw_tree_metadata);
  exact([rawTree.sha,rawTree.truncated],[inv.raw_tree,false],"whole exact original tree");
  const rawTreeBlobs=rawTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0]));
  exact(rawTreeBlobs,inv.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole tree paths identities/sizes equal inventory");
  const originalCompanions={"RUN.json":refs.run,"JOBS.json":refs.jobs,"ORIGINAL_RESULT.json":refs.result,"ORIGINAL_INVENTORY.json":refs.inventory,"RAW_TREE.json":D.raw_tree_metadata.pin,"ORIGINAL_LOG.txt":custody.original_job_log,"ORIGINAL_LOG_RECEIPT.json":D.original_log_receipt.pin,"ORIGINAL_LOG_ENTRY.json":D.original_log_entry.pin};
  for(const [name,pin] of Object.entries(originalCompanions)){
    require(pinOK(pin),"whole original companion "+name);
    const path=metadataPrefix+name,first=physicalPaths.get(path),second=companionPaths.get(path);
    require(first!==undefined||second!==undefined,"companion physically present "+name);
    if(first!==undefined)exact(first,pin.git_blob,"original-checkpoint companion "+name);
    if(second!==undefined)exact(second,pin.git_blob,"additive-checkpoint companion "+name);
  }
  const observationCompanions={"ROOT_CUSTODY.json":refs.custody,"COMPLETE_MEMBER_READBACK.json":D.member_readback.pin,"OBSERVER_PEER.json":B.observer_peer,"OBSERVER_ENTRY.json":D.observer_entry.pin,"OBSERVATION.json":D.observation.pin,"OBSERVER_RECEIPT.json":D.observer_receipt.pin,"observer-bound/Observer.mjs":B.observer,"observer-bound/PLAN.json":B.plan,"observer-bound/SCHEMA.json":B.observer_schema,"observer-bound/INTERFACE.json":B.observer_interface,"observer-bound/ACTUAL_INPUT.json":D.observer_input.pin};
  for(const [name,pin] of Object.entries(observationCompanions))exact(companionPaths.get(metadataPrefix+name),pin.git_blob,"physical observer companion "+name);
  for(const row of rb.members){require(row.matched===true,"complete member match "+row.path);exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"whole-read physical placement "+row.path);}
  exact([custody.run_id,custody.job_id,custody.head,custody.stage,custody.attempt,custody.run_number],[B.origin.run_id,B.origin.job_id,B.origin.head,B.origin.stage,1,1],"whole readback exact original origin");
  exact([custody.result_record.pin,custody.result_record.result],[refs.result,native.result],"whole Root result-record custody");
  const logReceipt=read(D.original_log_receipt,"sole original log receipt",B.actual_evidence.original_log_receipt);
  const logEntry=read(D.original_log_entry,"sole original log entry",B.actual_evidence.original_log_entry);
  exact([logReceipt.schema,logReceipt.origin,logReceipt.complete_original_job_log_requests,logReceipt.original_result_marker_count],["P196_NATIVE37_ROOT_ORIGINAL_LOG_RECEIPT_V1",B.origin,1,1],"one original complete log receipt");
  exact([logReceipt.entry,logReceipt.log],[D.original_log_entry.pin,custody.original_job_log],"one actual log exact entry and full saved bytes");
  exact([logEntry.schema,logEntry.origin,logEntry.operation,logEntry.automatic_retry,logEntry.compiler_invocations_by_reader],["P196_NATIVE37_ROOT_ORIGINAL_LOG_ENTRY_V1",B.origin,"ONE_COMPLETE_ORIGINAL_JOB_LOG_READ",false,0],"sole log entry and no automatic retry");
  exact([logReceipt.source_type_provider_invocations_by_reader,custody.source_compiler_invocations_by_custody,custody.type_compiler_invocations_by_custody],[0,0,0],"custody no compiler replay");
  exact([logReceipt.complete_original_job_log_requests,custody.original_job_log_requests],[B.observer_execution.original_job_log_requests,1],"one original log distinct from immutable metadata reads");
  exact(observerReceipt.schema,"P196_FINITE196_NATIVE37_OBSERVER_INVOCATION_RECEIPT_V1","compact actual observer receipt schema");
  exact([observerReceipt.status,observerReceipt.result,observerReceipt.findings],["COMPLETED",D.observation.pin,[]],"one completed exact valid result retained");
  exact([observerReceipt.source,observerReceipt.plan,observerReceipt.input,observerReceipt.peer],[B.observer,B.plan,D.observer_input.pin,B.observer_peer],"actual receipt exact source/plan/input/peer");
  exact([observerReceipt.observer_invocations,observerReceipt.actual_member_reads,observerReceipt.old_original_endpoint_requests,observerReceipt.source_type_provider_invocations],[1,inv.file_count,0,0],"one actual observer all80 members with no replay");
  exact([B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.valid_results,B.observer_execution.original_job_log_requests],[1,1,1,1],"current one complete valid observation separate from prior32");
  const observerEntry=read(D.observer_entry,"actual observer entry",B.actual_evidence.observer_entry);
  exact(observerReceipt.entry,D.observer_entry.pin,"receipt exact entry");
  exact([observerEntry.schema,observerEntry.status],["P196_FINITE196_NATIVE37_OBSERVER_ENTRY_V1","ROOT_BOUND_OBSERVER_ENTERING"],"exact actual observer entry");
  exact(observerEntry.subject,{source:B.observer,plan:B.plan,schema:B.observer_schema,interface:B.observer_interface},"actual entry full exact observer tuple");
  exact([observerEntry.peer,observerEntry.input,observerEntry.origin,observerEntry.current_member_readback],[B.observer_peer,D.observer_input.pin,B.origin,D.member_readback.pin],"entry exact origin/input/custody");
  exact([observerEntry.observation_invocations,observerEntry.old_original_endpoint_requests,observerEntry.source_type_provider_invocations],[1,0,0],"observer entry pure boundary");
  const observerPeer=read(D.observer_peer,"distinct closed observer peer",B.observer_peer);
  exact([observerPeer.schema,observerPeer.status,observerPeer.findings],["P196_FINITE196_NATIVE37_ROOT_OBSERVER_PEER_V1","CLOSED_COMPACT_FINITE196_NATIVE37_OBSERVER",[]],"closed exact observer peer");
  exact(observerPeer.subject,observerEntry.subject,"peer and entry identical full tuple");
  exact(observerPeer.comparisons,191,"complete current observer static checks");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"observer no proof or old endpoint replay");
  exact(plan.current_publication_history,B.current_native37_publication_history,"whole current publication history");
  const publicationReceipt=read(D.current_publication_receipt,"original activation receipt",B.current_native37_publication_history.activation_receipt);
  exact([publicationReceipt.schema,publicationReceipt.publisher_invocations,publicationReceipt.publication_successful,publicationReceipt.findings],["P196_NATIVE37_ROOT_PUBLISHER_RECEIPT_V1",1,true,[]],"one successful original publication");
  const publicationEntry=read(D.current_publication_entry,"original publisher entry",B.current_native37_publication_history.publisher_entry);
  exact([publicationEntry.schema,publicationEntry.status],["P196_NATIVE37_ROOT_PUBLISHER_ENTRY_V1","ROOT_ENTERING_REVIEWED_FIXED_NINE_PUBLISHER_ONCE"],"exact publisher entry");
  exact(publicationReceipt.entry,D.current_publication_entry.pin,"receipt binds publisher entry");
  exact(publicationEntry.publisher,B.control_publisher,"reviewed publisher identity");
  exact(publicationEntry.automatic_retry_allowed,false,"no automatic retry");
  exact([publicationEntry.controller,publicationEntry.manifest,publicationEntry.workflow,publicationEntry.peer,publicationEntry.release],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"entry exact controls/release");
  const publicationSuccess=read(D.current_publication_result,"separately saved publication result",B.current_native37_publication_history.publication_result);
  exact(publicationReceipt.result,D.current_publication_result.pin,"receipt exact complete external result pin");
  exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.ref.success,publicationSuccess.checks],[B.origin.stage,B.origin.head,refs.activation,true,6],"original activation with six successful parent checks");
  exact([publicationReceipt.head,publicationReceipt.actual_parent,publicationReceipt.activation],[B.origin.head,B.origin.stage,refs.activation],"receipt actual head/parent/activation");
  exact([publicationReceipt.source_type_calls_by_publisher,publicationReceipt.old_original_endpoint_requests],[0,0],"publisher no proof or old endpoint replay");
  exact([native.activation.controller,native.activation.manifest,native.activation.workflow,native.activation.peer,native.activation.release],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"activation exact frozen controls");
  exact([native.activation.source_count,native.activation.full_public_type_count,native.activation.ordered_audit_count,native.activation.prior_provider_compiler_invocations_authorized],[B.expected_counts.new_sources,B.expected_counts.public_types,B.expected_counts.ordered_audits,0],"fixed9/28 activation and no provider replay");
  exact([B.current_native37_publication_history.publisher_invocations,B.current_native37_publication_history.actual_native_activations],[1,1],"publisher1/native1");
  exact([B.current_native37_publication_history.actual_activation_parent,B.current_native37_publication_history.actual_activation_head],[B.origin.stage,B.origin.head],"actual parent/head history");
  exact([publicationEntry.stage.commit,publicationEntry.stage_readback],[B.current_native37_publication_history.initial_stage_checkpoint,B.current_native37_publication_history.initial_stage_readback],"original physical publication stage");
  const expectedControlRows=["controller","manifest","workflow","peer","release"].map(name=>({name,path:name==="workflow"?plan.workflow_path:plan.checkpoint_root+"/"+({controller:"CONTROLLER.py",manifest:"MANIFEST.json",peer:"PEER.json",release:"ROOT_RELEASE.json"}[name]),pin:plan.frozen[name==="peer"?"control_peer":name]}));
  const publisherSource=D.current_publisher_source;
  require(publisherSource&&typeof publisherSource.raw==="string"&&pinOK(publisherSource.pin),"whole reviewed publisher source");
  exact(textPin(publisherSource.raw),publisherSource.pin,"publisher whole-byte identity");exact(publisherSource.pin,B.control_publisher,"exact reviewed publisher");
  for(const token of ['const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});','checks:checks.length','return{activation_absent:true};','throw Error("native37 actual-parent mismatch "+name)','force:false','release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"','Object.prototype.hasOwnProperty.call(release,k)'])require(publisherSource.raw.includes(token),"literal reviewed publisher guard "+token);
  const rootRelease=read(D.current_release,"whole flat Root release",plan.frozen.release);
  const rootPeer=read(D.current_control_peer,"whole Root control peer",plan.frozen.control_peer);
  exact([rootRelease.schema,rootRelease.status],["P196_ROOT_FINITE196_NATIVE37_RELEASE_V1","ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"],"exact flat release");
  for(const [name,pin] of Object.entries({controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,peer:plan.frozen.control_peer,publisher:B.control_publisher}))exact(rootRelease[name],pin,"literal flat release "+name);
  exact([rootPeer.schema,rootPeer.status,rootPeer.findings],["P196_ROOT_FINITE196_NATIVE37_CONTROL_PEER_V1","CLOSED_COMPACT_FINITE196_NATIVE37_CONTROL",[]],"distinct current control peer");
  exact(rootPeer.subject,{controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,publisher:B.control_publisher},"complete current control subject");
  exact(rootRelease.authority,{providers:B.prior_providers,current:B.prior_consumption,ratification:B.prior_native34_ratification},"actual195 Root release authority");
  exact([rootRelease.counts,rootRelease.limits],[plan.counts,plan.limits],"frozen counts/runtime limits");
  exact([rootRelease.automatic_retry_allowed,rootRelease.prior_provider_compiler_invocations_authorized],[false,0],"release no retry or provider recompilation");
  exact([rootRelease.closed_original36,rootPeer.zero36_closure],[B.prior_native36_zero_entry_history.closure,B.prior_native36_zero_entry_history.closure],"separate closed36 history");
  exact([rootRelease.actual_complete_Python_receipt,rootPeer.actual_complete_Python.receipt,publicationEntry.actual_full_Python_validation],[B.actual_complete_validation_preflight.receipt,B.actual_complete_validation_preflight.receipt,B.actual_complete_validation_preflight.receipt],"actual data gate separate from source admission");
  const initialStageReadback=read(D.current_initial_stage_readback,"whole original control-stage readback",B.current_native37_publication_history.initial_stage_readback);
  exact([initialStageReadback.schema,initialStageReadback.status,initialStageReadback.commit,initialStageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.current_native37_publication_history.initial_stage_checkpoint,0],"original staged control custody");
  require(initialStageReadback.checks.length===initialStageReadback.paths&&initialStageReadback.checks.every(r=>r.matched===true),"all staged control paths match");
  for(const row of expectedControlRows)require(initialStageReadback.checks.some(x=>x.path===row.path&&x.sha===row.pin.git_blob&&x.matched===true),"exact canonical staged control "+row.name);
  exact([native.result.old_original_endpoint_requests,native.result.git_ref_changes],[0,0],"original result no prior endpoint or ref action");
  exact(native.activation.prior_provider_compiler_invocations_authorized,0,"activation no prior provider recompilation");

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
  if(consumed.length)exact(obs.restored_providers,195,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===195,"preentry restore scope");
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
  const totalProviders=195+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1130+consumed.length,"only actually consumed fresh identities added");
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
  return {prior,ledger,priorAdoption,obs,admissions,consumed,uninvoked,rejected,unresolved,notEntered,ids,selectedEvidence};
}

const NATIVE38_ADOPTION_BINDINGS = {"schema":"P196_FINITE196_NATIVE38_ADOPTION_BINDINGS_V1","plan":{"git_blob":"b50d4ae873ae389b4b4dc26d6336f47941338e72","bytes":623921,"sha256":"82a7ed41a29575f0dceb5aca2d481b47f6a5c0fd6b9cd52a0663230dc9fa7264"},"observer":{"git_blob":"9293091ec008cf02c41481481c7d772187996a28","bytes":29366,"sha256":"6a76204b2135f12c1fce8c58b88bbc24bf9cf13301c1d2c222d577f4c1535ff0"},"observer_peer":{"git_blob":"14d6afdda1ff42f9a1ca52f3fbac8e092a7e4385","bytes":2383,"sha256":"6fc07514c340131c8b68a90b1af97bc4668930f38d666c14ae95c26463f42490"},"prior_providers":{"git_blob":"48a45485177cff28e70bd2680792dee4f2c797cd","bytes":941324,"sha256":"0ac0632c0499267ea55be4bf3c67ac9b79d1bfcea083d94946ed3e44aa3a622c"},"prior_consumption":{"git_blob":"515846d200c49c85ae5ffaa0242478ae18f7cd28","bytes":59167,"sha256":"b2880f1c5dab7410e1af0c545adb734bd1752295113b4deb8852f0e2ce4b0354"},"prior_adoption":{"git_blob":"0073d038944cbeb0fcccc1c230921d9e7c093cc6","bytes":158428,"sha256":"d2f6d9de5c5d10b418b95f1c081926e866f30d726ab4df8b2e5dbe6619f53156"},"origin":{"run_id":53265041620,"job_id":164952460534,"head":"6a0a014ce25c0f13b89bcfec6028ac997f1277c1","stage":"0cbef239c02adc97514cf8df9af3b3e014baa50b","attempt":1,"run_number":1},"expected_counts":{"copied_providers":198,"copied_object_bytes":109550152,"new_sources":12,"source_bytes":171762,"drivers":12,"driver_bytes":21834,"public_types":26,"ordered_audits":26},"parent_schemas":{"providers":"P196_ACTUAL198_QUALIFIED_PROVIDER_TABLE_V1","current":"P196_CURRENT_ORIGINAL1137_CONSUMPTION_V1","adoption":"P196_FINITE196_NATIVE37_ROOT_ADOPTION_V1"},"historical_native11_pre_entry":{"closure":{"git_blob":"b2c7ec06304b93204cb5f67e1b79aa5426443d37","bytes":6495,"sha256":"d8eb74a4a965ac99fd75702745bde8023c0c2954952e3259fe91739a29514805"},"status":"CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY","source_entries":0,"type_entries":0,"admissions":0,"consumption_delta":0,"actual_observer_invocations":0,"retained_authority":{"adoption":{"git_blob":"737545e4e9212e2675baa2e8200ed6d2d9ca96b9","bytes":51744,"sha256":"da02b2ba7f2a373e984dd22d21168e2f24ab9bb8e95fc3854f82b37b7aac869a"},"actual127":{"git_blob":"4f02b3f52166e8990e2f20c9f2b2892ade9b0f28","bytes":524384,"sha256":"c43a7e877c601875faf7708c5a6f4b4615ec16ea6aa0c7398654c8672b5746da"},"current1033":{"git_blob":"708a03f97f0c1bbef749111990714e67cd05c71a","bytes":52313,"sha256":"20874ead933eef365025266a2bae914444ad63896c9b21e06838a8218d721665"}},"all_selected_sources_remain_unentered":true},"prior_native12_adoption":{"git_blob":"2e001c14b733a1586bbc3c59a88cf0d230514521","bytes":36316,"sha256":"9cd2bef2690fa0ac4edb1e3d8e043e2e61645ca2b15592bb1b0899d1b3104031"},"prior_held_base_safety_adoption":{"git_blob":"18824a3472d6f46ea179a80c35663500ea47acee","bytes":22204,"sha256":"1adbadc1c7a391d15690dae59f4f89e034fe54380f16716f7602b1f70e70040c"},"actual_evidence":{"observation":{"git_blob":"82704e637aa51d06abc1155e2daaf76b3c85ce2d","bytes":164617,"sha256":"4f7bc4944d3808647dc89f40342ef4ade3bec8e23cab838c6dc78455112854d0"},"observer_input":{"git_blob":"56ea96396c4b61bf91127ef07e303035ddc4b747","bytes":58331,"sha256":"47b9b6ba3c87a1597b5d48ce71e4d1b816578ace65d25d47bf937cf6f595aebd"},"member_readback":{"git_blob":"965b6266b2c23273325bafe7f9e8125732db68b9","bytes":7448,"sha256":"dca0f0d4cb4853630c5192f29f6338241958a2888cbda7e91ee368f3992033dc"},"initial_member_readback":{"git_blob":"e63e93de471b4e24300c6aa6ddbd60a052d2624b","bytes":38052,"sha256":"f352556c34212224ae2b50c092e11925f14ea124e5f958c453fb05fea7ae6fe5"},"custody":{"git_blob":"aac6a27eb2db7a5c16595acb473b9a1af8eaeee3","bytes":3609,"sha256":"c7d89499f6d3e6cef734fc17b6dd758c3270f77623527d65528505290ddfd012"},"physical_stage_readback":{"git_blob":"da42852ebcb81da960a071a65707a5e541632c3b","bytes":51825,"sha256":"7998061e1fcdae96b75bf6822a9d5cd5c5e58ec86d8e8a9f71ff4acb3469ec2d"},"companion_stage_readback":{"git_blob":"e6d9a09e1cacc4bcf97206e7fb5738263e9372d5","bytes":25835,"sha256":"a42ee877e7c7db6a9e557b74d4bacca74084be800ee231ba15950aed57425047"},"observer_receipt":{"git_blob":"6e87a2f7f426125c728dfdf6bd4df8b187b9a013","bytes":1818,"sha256":"0c56a75e1f3a5d3ba141af92ebee123615a244a9070e25a8dc9293aba064c2f2"},"observer_entry":{"git_blob":"1c6d38864f67d92f2a66e656d533c032afd5bf4f","bytes":1221,"sha256":"23544f46f780ad8c91f26856f509798c8d128712e9295283d6cc883bfb4328e6"},"original_log_receipt":{"git_blob":"5d7e6843932c56a61aadd3fc4e29d34c8b388e60","bytes":885,"sha256":"99ba2738db3c867a6c7ab03e3db44bd9a10c9defa6df2956ff543d515a6b4c04"},"original_log_entry":{"git_blob":"988aabed213d4f9094c1db547ce23c86a3cb287f","bytes":266,"sha256":"ef30f1a70913ca9a1ae2fb2257edea9a4acac6a3eda44845dabe83f314e38db2"},"raw_tree_metadata":{"git_blob":"a0e438e9f6afa35838ecec246b1d1e57bb25dac1","bytes":41713,"sha256":"468dd1fd3f60c7c60c60318dc5aa1ab896a51e18b41474174ab8215cf7c8c0dc"},"physical_commit":"0306594866c1ee64f9885885cc5c2287fb8c4460","raw_tree":"72abfba76ba78af81ce3a1d101d1ff92ff45deb3"},"observer_execution":{"actual_observer_invocations":1,"complete_results":1,"valid_results":1,"original_job_log_requests":1},"prior_native16_observer_execution":{"actual_observer_invocations":2,"complete_results":1,"original_job_log_requests":1,"first_invocation_status":"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE","first_invocation_completion":"NOT_ASSERTED","invalid_serialization":{"git_blob":"0967ef424bce6791893e9a57bb952f80fd536e93","bytes":3,"sha256":"ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"}},"prior_native16_observer_history":{"observer":{"git_blob":"ff0d8877452e0e2e1b3f5e60d5b1105b4d207a24","bytes":29366,"sha256":"01b382470205df761af52ba423549117c15d60f01e8a7d8cc2d7d8bc6587b8f9"},"plan":{"git_blob":"0c2253aa9c204ec2b66b2882ec1419aa23f36c3b","bytes":199180,"sha256":"66935364388ba11ee46d2942162ce33687d41fb042a49d98dd16ed6160edf7a6"},"input":{"git_blob":"e5cc0fc760b0433c7d93097352f3cbaea6dcb622","bytes":41191,"sha256":"8f74217b4d397cd68da02f0afec94beacca6eaec7cc7ad83782d277e67436785"},"valid_observation":{"git_blob":"c3385d0d457f3556ba036fcec99f566839d50c08","bytes":89029,"sha256":"40cd48ea1b06a4635a27cd81f2b4a19f8da5f08c87ee5a46ec84cae182f4d8ea"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"},"ratification":{"git_blob":"4d837c8e839728dc9bf1c096d27c7f9984caad6c","bytes":3897,"sha256":"4447609be3ab827a1421101e92e682ccd413fdbaa3f1aefd568ad2a015b7fc44"}},"prior_native17_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native17_ratification":{"git_blob":"b257cd6900e2b524fa525d7d11575f766068309f","bytes":3724,"sha256":"42bfb8ee5a499ef565c48d0037e4489fc86da037ae4983d6ec2f1504e0356f7e"},"prior_native18_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native18_ratification":{"git_blob":"4c893c6a850becf69f18b2ca03cc345866f2bcb0","bytes":4057,"sha256":"c93e30e06af69a501754e8c62d5ba3bbaef98df5c4f9faaf201b2fc541cff10f"},"prior_native19_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native19_ratification":{"git_blob":"5d7cae83d7adfbabef03ec04eed0755036ad6c1c","bytes":3985,"sha256":"d2d75033eeab0036323ac3b6a033f58d52378e2e4f28850c9bba2148ccfba91d"},"prior_native20_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native20_ratification":{"git_blob":"657d6c000f8f4923c84dda6c8cdc3bd4a2955bf7","bytes":4696,"sha256":"9270d0b9f4683c1a017b8c5ff379b4629221f1b8f599a5c8ebe2d5871e24d323"},"prior_native21_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native21_ratification":{"git_blob":"b2fe4f45c4086850145ffdfe8e282f10ec8ec039","bytes":6056,"sha256":"b34726bd01aee22d88dddff1943561a8595c75c09826ba50eff302cc196a43e0"},"prior_native22_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native22_ratification":{"git_blob":"ce506f15df7d2e8ca019f88652f61231b589356e","bytes":5402,"sha256":"2c417177fd5a4e5a75a415da357f187af41aa6cdbeebb312059f6c797dd74c7b"},"prior_native23_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native23_ratification":{"git_blob":"3ae00d0e092328b95a13249ba4ff5b257f083779","bytes":6008,"sha256":"8d79fee9fa9a38b0264c5e6d5d5d81245847093be62103e74bad2bd074a87e40"},"prior_native23_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"activation_receipt":{"git_blob":"4032717e17b1db7d9d83ff2beb39b6894cb14d0e","bytes":3863,"sha256":"cee75369c025fa003844a29e5c26367668fe5da35c5f30656d45f63f6e16e2f8"},"lost_CAS_no_entry":{"git_blob":"7f8c92af2f650c1c391c8acf081c232ad6500737","bytes":1001,"sha256":"7d179abe8249939286003b57970e9ed74f7121e8e70050ef470ce14fee585856"}},"prior_native24_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native24_ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"},"prior_native24_data_adopter_history":{"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"receipt":{"git_blob":"f207a1f3d6ed08b21e0b94b432f34dc75a8a8fe0","bytes":2156,"sha256":"1464a95cc2fabb95324878a1b2f0d0836438fd0ced4f5980a6a1c6ff37004335"},"resolved_history":{"git_blob":"54da658a06dac49865d21013b83da3553789b9b5","bytes":1404,"sha256":"2c63fc8334f7726b6ca360e04024c6f615655c2641d275892bc2c41e3f28d154"},"initial_uncertainty":{"git_blob":"c4a0cbb96a778cbdf7aefc775deafddb49a11d4e","bytes":1573,"sha256":"ae9af6a0cb2f6966a7911dead365ac1759b72547b8e4051efcda131df099b3a6"},"execution":{"original_log_requests":1,"actual_observer_invocations":1,"complete_observer_results":1,"actual_adopter_invocations":2,"complete_adopter_results":2,"distinct_adopter_results":1,"actual_native_activations":1,"publisher_invocations":1,"prior_provider_or_type_replays":0,"old_original_endpoint_requests":0}},"prior_native25_zero_entry_history":{"closure":{"git_blob":"66ef5172799a2c4a408b25c7ae9c3a7c33058c1b","bytes":7155,"sha256":"ba1c1ca32271c5d90f83edce5e44d19cb666c41ffa3eb7d02f5a13797cf3192a"},"observation":{"git_blob":"ca25c784cc911b0ee4a12c253d6dd7c45c23a9b5","bytes":18065,"sha256":"a72bbbee8c2248b2bf77a7da8de13afbbcde7861746c3b678013df02bcddbd1b"},"observer_peer":{"git_blob":"400f618dcb47c12b372f54896c578619b3289721","bytes":4308,"sha256":"0a89ee3dd37036a6ed2bd1fbe1218d3cfa4dde581baadd815d78af790d1bfe7d"},"observer_receipt":{"git_blob":"9b5f8219515da0658d953fc96f82a7efef2af5c3","bytes":1804,"sha256":"8c72c4ee834cdf42f352eadafb5169aa8ca5b5221840c08feb505319b282adfa"},"member_readback":{"git_blob":"66f97a0dccab3985c2de46864b2984a2e09cfab5","bytes":4861,"sha256":"757e32054d901f0959ef8e75aed1442f2ea337fee7846d31d765c3f536742cab"},"physical_checkpoint":{"commit":"f692656bf9651f75a494ce2b9ec383d4c8749147","tree":"1a51d7415cf48c2b7ddc38d628451a9c0c9fe29f","parent":"ef92f636bd090ccc337f44472dee2ea036f1b5a2","paths":41,"attempt":1},"physical_readback":{"git_blob":"bd41513224d73a34b37d4b056ba25212c39e7885","bytes":7872,"sha256":"a012a3ec109ee61d9dc3d938c3a10eed5f411772e7044036823696703d133f4f"},"counts":{"selected_sources":5,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"explicit_uninvoked_sources":5,"unresolved_sources":0,"original_members":12,"original_member_bytes":146979},"execution":{"publisher_invocations":1,"actual_native_activations":1,"actual_observer_invocations":1,"complete_observer_results":1,"original_job_log_requests":1,"actual_adopter_invocations":0,"prior_source_or_type_replays":0,"old_original_endpoint_requests":0},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifPrimitiveTwoObstruction","source":{"git_blob":"e4984ca008c12ff45ba913302fcaa36e6c156449","bytes":7887,"sha256":"eb86cb42e944b180ba00a50751ff0d5d181989395ffb96ba6902e1a4120c6b3f"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":1,"module":"P196.OriginalMotifEighteenObstruction","source":{"git_blob":"42ae994aa147bee5ef5730fd82082eef60972294","bytes":23934,"sha256":"9ae66af54f9cb3f7b04aaf79984bcd99a53ff885322a3ead694509fa987151ec"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":2,"module":"P196.OriginalMotifNineRightDefect","source":{"git_blob":"d3261c226a98fb0c1a1a4e09a1bc4924023759e8","bytes":6846,"sha256":"10fca388efff7eb4a86ee565ca2628963ffd922af7099aae1d8b6fcbd1e2ce3b"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":3,"module":"P196.OriginalMotifNineLocalSignFlip","source":{"git_blob":"a9b44d775da373fc12a97b6cd97746e72bda79ff","bytes":4690,"sha256":"a9734402e7d073def8c5aa5f66b9e69c65f1eee5a23e7828f6096c510bc769f6"},"status":"EXPLICIT_UNINVOKED","consumed":false},{"index":4,"module":"P196.OriginalMotifNineReturnSigns","source":{"git_blob":"69887b64608e4b069a988865ddf80beb6555bfc6","bytes":27108,"sha256":"71d1a5f1d569fb625a661272a6237885183ec87b5405dfff8b92bbfbc18cc5b6"},"status":"EXPLICIT_UNINVOKED","consumed":false}],"unchanged_authority":{"providers":{"git_blob":"33013ff208a6945b5c5f58bc9576e15ceddcd913","bytes":748651,"sha256":"3f6cc178e3503989406ee8e47474725ffa68cb278261998332162b7cebcedc5a"},"current":{"git_blob":"08b13e10bc1f7f9eaa37f4a2d067a86400c906b6","bytes":54806,"sha256":"206a6e56d07ec85e31ffa8d65cbeeaf8ab20960535645c65ef9eb3e99f618bdc"},"adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"ratification":{"git_blob":"d2ef2ed897f8f67376c16c51e194b9ec79ec43b2","bytes":6508,"sha256":"e6538b460d5ce7db27870538501c0db5bfe43799a1db40a5228ab676142db796"}},"new_adoption_created":false},"prior_native24_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"50f5b6d778105c16edf13923daa17428fb21108a","bytes":3807,"sha256":"a14d7b9d7d3740aa3294f30d58fdeac045436400ba22a36cc2241c832525c46d"}},"prior_native26_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native26_ratification":{"git_blob":"5a8cae0bb3626bc63570f8623c7d649739bd6e56","bytes":14858,"sha256":"36b4e4e212fc50593863489755dfa17a49e5f1d858046dc62e1ab2ebb62e0513"},"prior_native26_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"3c35917a3f611dc2dfa61d035e6073efec3c7e78","bytes":1860,"sha256":"5fa47fc8f16121ee7c0c74436b94e6acd4f8aa124847677703b80cc101dd2c61"}},"prior_native26_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"306eec71390a486e5002ca44df56e8d3b5ca5775","bytes":4056,"sha256":"b239f8b6f92c160156b3733f536737791542f0a03628c75a1cb95668ae4bcff8"}},"historical_native24_adoption":{"git_blob":"9b6b3e7a221ef263e7cc5600843b52f75e3fed16","bytes":39334,"sha256":"328adc9751a3194972e6999eaa7b4c26301b429c8f3fb609555f5c640458df99"},"prior_native27_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native27_ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"prior_native27_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fa89b161b05a75a42dc46076c299c0d6ef900a52","bytes":1950,"sha256":"8ddcd1fabfdb803072c2a0364b037bcd067df9793534ae4d2205781af60d512a"}},"prior_native27_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"a887365c78790b766eca5a58d7c976753304546a","bytes":15117,"sha256":"16362fcb41411952ba1f9e4c6df6db107d132e2a7369d8bd4d7bb75c7ab47dd8"},"origin":{"run_id":53215930039,"job_id":164795233452,"head":"0ea36d9d90bf7bae5dfb122e2d2124941d879808","stage":"48d968815e9e16a7a9638bba03363b4d5e8ae023","attempt":1,"run_number":1}},"historical_native26_adoption":{"git_blob":"6e0d52122235e2740dc67e5e5da6d041aea0c832","bytes":74256,"sha256":"acd42a2e486693f349d3247e12a0c726d92bc6f3022265ed0c5919d22a37c2cd"},"prior_native28_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native28_ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"prior_native28_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"fdfccf2a90314687ac42af5ffd28cbe3bc878a3f","bytes":2014,"sha256":"c7afb3cb417c56ebdb20aec6ef297912fca763aab3b14a450b7b296c36e663a2"}},"prior_native28_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"ratification":{"git_blob":"7931a6ed1812e391e54f82f07fd72c907554a02b","bytes":23486,"sha256":"e19b18dc3ef920bf4146102d49e3de3ee4e9e179add61dccedb3a751b9a536e5"},"origin":{"run_id":53219481196,"job_id":164806450518,"head":"cc8b5a0ca4778b517199484dc3156aeabc707fb2","stage":"76977dad85e0e41d646cf8c24b7e1bb6b6ac535a","attempt":1,"run_number":1}},"historical_native27_adoption":{"git_blob":"78826c7bff553ec8756c1a9eb7ebd97258d77418","bytes":65174,"sha256":"673dd9a230b2bf7a830bd0bd4469043ea3d9ba6a6a3889f45a42d4f77c73bf4a"},"actual_physical_checkpoint":{"commit":"0306594866c1ee64f9885885cc5c2287fb8c4460","tree":"4b47645ef38ebdf35a679718f49d4419f7a35c5d","parent":"04f3b9d7bf9c22cd04a04927cd2585f6b5fb3a82","paths":262},"actual_member_prefix":"research/checkpoints/494839-finite196-native38/original/","prior_native29_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native29_ratification":{"git_blob":"cf601f9d9a09176e7c9e8081828df4ba4cd70d99","bytes":50596,"sha256":"ec5021b142cabe9fbe55148706669af0c4f118e4388dac5b3884688a711071f7"},"prior_native29_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"0fcb517056abbef54111d338b5840cbe8d6f40f6","bytes":2398,"sha256":"3abd61f6c67f774a33753ac906d924bfb0247eeb4946b92895d820a94b2ffef1"}},"prior_native29_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"ae73cf14d249530ede3e43f4dbc67281bb0ad4a8","bytes":1843,"sha256":"f0a4edfc4eadc2e8758ae48159ecd0c87602ac05a0ff69d05704ec2be5d403c9"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"35254a0496051e04b74228aa75402744d83ec5b5","bytes":349,"sha256":"e699ce6c06d6d0a260834c47fe013a1de3fa9d98bb12729c8276505b579399b1"},"activation_receipt":{"git_blob":"2d0c311192a59b807505f23a380c042f60ed36eb","bytes":2697,"sha256":"7f5fb6fb0cc3289200262c0b4dfc9200779354219710159f4ba79066480e3e62"},"canonical_path_readback":{"git_blob":"fc0a09d1767f0fe84564c5e9147cc0feb8739ae4","bytes":1369,"sha256":"7932477c626d1e4de7888d9ed7a82c69ff8ff56b920e2769e3bfff13587afda7"},"qualification":"The first call failed on a read-only uppercase-path lookup before activation creation. Root added the identical controller blob at the already-required uppercase path. The second publisher call created the sole original native activation; no compiler replay occurred."},"historical_native28_adoption":{"git_blob":"f09d7ee1111db9b04831cbc8e6328efc01042000","bytes":65653,"sha256":"24658d4272f9a31689c11b4fa9fffb207d24319a1a711dea855c777036db153e"},"control_publisher":{"git_blob":"2029afd894fcb8ad300d68a66ef521ed6f325fc4","bytes":5163,"sha256":"4d3104c9b19da81184dac996b047152aa840f1b1a9629b32bb2e06241ae025e2"},"observer_interface":{"git_blob":"e75f40450e86060e528585adb0fa5ccf9cd1c9cc","bytes":16260,"sha256":"2346a04c934d3ae8adeeaeca38bf8ff122a69689597ef9a7085ec7c9cc297a76"},"historical_native29_adoption":{"git_blob":"e5fb1b1d7f6da1840294872fd4c2e282f1a18422","bytes":127527,"sha256":"17b6cfa949e4369bccc4d2ae14653b9b4d30c1ac11365c92617073d6852d436a"},"prior_native30_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native30_ratification":{"git_blob":"f2ca998e11cfce605a716f6e94e87f813f6d18d2","bytes":40806,"sha256":"607e58bcf9a63f59eb5f4f2c72e064a57bb70e26f60811eee3aa6a0b3a4605b5"},"prior_native30_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"d428dec337ec71c69ee86b56a640599db619af81","bytes":2433,"sha256":"ed25deeaba8d1b4d0953f23562c72ab369e4c1314a52f850cc9e117e5b4373c4"}},"prior_native30_publication_history":{"publisher_invocations":2,"actual_native_activations":1,"first_publisher_preentry_failure":{"git_blob":"04faf0c46016a1d14883d29cb5003e07052c8c81","bytes":2916,"sha256":"eac93167a72e182b4a895493b8c1967f8aa511a718fb383a96cdf500b41755a1"},"first_publisher_activation_creations":0,"first_publisher_ref_actions":0,"second_publisher_result":{"git_blob":"4bf40d6e7825cc3f1b465944b2a6536f6c959979","bytes":349,"sha256":"5fef2733308733afeea838f7edea7f0bcdbaa3b44148a1a36478ac719936cf1c"},"activation_receipt":{"git_blob":"648678119768f85f38b6784c7630dcebbcb3ad89","bytes":4823,"sha256":"4000b5661ffdbb5f6b8363295529c4ca02f45415150c3e76d774ceef78c66843"},"initial_stage_checkpoint":"ca4462d51a299246bc5b7ade12570d35508683ce","initial_stage_readback":{"git_blob":"cdd61922caa7e2468617020b835f013302d5c7dc","bytes":7883,"sha256":"4ae296a8c3c8c612c6c473b2b34d54103d048c715269d04f78063c3342fb2f9c"},"first_failure_actual_parent":"3224640daa93eb84b2ab8f4abde696312d94cd32","actual_activation_parent":"5cd543ebca036632f84377b02bbb2fac254fad80","actual_parent_checks":[{"name":"controller","path":"research/checkpoints/494839-finite196-native30/CONTROLLER.py","pin":{"git_blob":"080c8d5a6b85a9a93c499ae7c1eb1bb683bd85dd","bytes":367131,"sha256":"2cde231693ad358abebb110798f26f3e161552a9b0db84797230f63c25c2f164"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native30/MANIFEST.json","pin":{"git_blob":"69699e1b2e12e88fd999080a7e7d4d31b80b184a","bytes":120984,"sha256":"9828517b78476026e5fd6665efa622f7dc4583ed969d8b422544624cc22b439c"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native30-once.yml","pin":{"git_blob":"b9b3f8e6c2405a26148b01ef7c62a544bb6ede6b","bytes":2733,"sha256":"ef3e2da2c9dddfb8e88f06567494522b441f3a4d7363005dec49b53c4879974d"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native30/PEER.json","pin":{"git_blob":"c75f9a09fed7378cf8b6d31bd4dfc54eade3cba7","bytes":7183,"sha256":"605bd9fd6e2fdac6607e789056c832d0168be96c84c853a74eda39e30ce25030"}},{"name":"release","path":"research/checkpoints/494839-finite196-native30/ROOT_RELEASE.json","pin":{"git_blob":"91eb20a9118753d365a23bc8cc52a170e5a4ec43","bytes":7906,"sha256":"131fe41c33fea6e087138f523b89dd6dd2822a54173e84ce87713a847a301186"}},{"activation_absent":true}],"qualification":"The first publisher call stopped at a read-only controller content fetch before any activation, tree, commit or ref creation. Root then read and hash-matched all five immutable files at that same first parent. The unchanged second publisher checked the five exact controls and absent activation at the later actual parent, then created the sole original native activation. Initial checkpoint and actual activation parent remain separately identified; no compiler replay occurred."},"actual_summary":{"admitted":5,"consumed":9,"rejected":4,"source_rejected":2,"held_source_objects":2,"uninvoked":3,"unresolved":0,"no_source_entry":0,"public_types":17,"ordered_audits":17,"new_object_bytes":3997984},"historical_native30_adoption":{"git_blob":"82b5da4b5fa5f90b296a81417ec2744785229e2b","bytes":95914,"sha256":"73559de41b9a37749b88b247bb0eba4805d993f2248083d0c3a905579ab6cd88"},"prior_native31_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native31_ratification":{"git_blob":"542c111e2ab9176af5f3a49d3f2abb74261b1470","bytes":34027,"sha256":"833c0c4fb4c647847566af6ac2dd158f8c1143ec0f6e7db01b6ed9f51a6be339"},"prior_native31_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"33a964c143801c95e67425da10af7cc9ba7e8e59","bytes":2609,"sha256":"84ddc94d91d5f234a5633fa0d8994213f7beb5dfc67ca11432f1f42692c8d345"}},"prior_native31_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"publication_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"initial_stage_checkpoint":"23dcbffd5b3de3e038ceca60e449f0ba292ea38e","initial_stage_readback":{"git_blob":"f18073170a15a216425a56a6f2bf4ae57d5e65cc","bytes":26707,"sha256":"053a6266c5c2c86e7db1918480f5bab71d770c7f836a7ee900238b765d8eb730"},"actual_activation_parent":"93bdab2b34b7ec889b3dabe8779c705158588d4c","actual_activation_head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"a3b48cc28ed214a23275fddcde282fe42af21195","bytes":5163,"sha256":"e57a9105aa9904dd3eced8feb519c15f59abbaafe277a7f3b31543ededfc76a0"},"returned_result":{"record":{"git_blob":"a6b2d211a6b4e3799410e3c3a185ac9713e46cbd","bytes":1126,"sha256":"cffcff81386b19ee862a4dda888a8feb32cbdb5e4ef0aeefba2cfc7094a081bb"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native31/CONTROLLER.py","pin":{"git_blob":"c8d5a19d878a664e0b3cf0c8098a637ac1cf438e","bytes":411837,"sha256":"fb5e7f9fb6821017af4d48fd73bf8cfda9aeec5852e46cf66ec02211f8884f61"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native31/MANIFEST.json","pin":{"git_blob":"d85672c468e9d4b87161de53412ac6f2f623ad35","bytes":120195,"sha256":"a7b1ddb08eded3f35691b91f8d4dff7d3d2f07b7eb69f1bc4a2b5920b5c31393"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native31-once.yml","pin":{"git_blob":"c55ae459f4e1287297116a4c14131a1006652bae","bytes":2733,"sha256":"79fdf9c100d9fb6e0b33b62a06f0caa03e87981088c49800c560f90e7a3b504a"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native31/PEER.json","pin":{"git_blob":"87f962ccaf87a9ca34d550f3abaee6c74d3c4b0d","bytes":10607,"sha256":"c5a9c541acdac64f4bc8f32edf0da6bbc6b4ac6a408c268ee452afb703064b7c"}},{"name":"release","path":"research/checkpoints/494839-finite196-native31/ROOT_RELEASE.json","pin":{"git_blob":"b34badb2d08fe04ab679816a3bc011b14215a32e","bytes":8025,"sha256":"b0b72286643c25815ddfa05284eddefa0dc1f36bf01222c66b0f41db5893ea6b"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP743 and the later actual activation parent remain separately identified. No publication failure, retry or second publisher call is inferred."},"prior_native32_observer_execution":{"actual_observer_invocations":2,"complete_results":2,"valid_results":1,"source_specific_invocations":1,"source_specific_complete_results":1,"original_job_log_requests":1},"prior_native32_ratification":{"git_blob":"0df945e34d692a437cacb3e0ea41e343b8fe9a48","bytes":33099,"sha256":"0e096c2007ba05bbc7a122be06a7402b9b5fabccb241ea134b2c5c032a3009d4"},"prior_native32_data_adopter_history":{"actual_adopter_invocations":1,"complete_adopter_results":1,"distinct_adopter_results":1,"receipt":{"git_blob":"7522c309ebedf79ca7b0fb92453610c7a1d438d6","bytes":2708,"sha256":"6b2a1ea0029add48a92fdeabd3638c054d764f45c73b06a4a8cbf938be4afd0c"}},"prior_native32_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"publisher_entry":{"git_blob":"a6a33a6ba4856c721081b0ef417d2da77df5170b","bytes":1870,"sha256":"95faea8f8c7190a854892405660926ece3db1c5e43fc454048647ebb35fe5f64"},"actual_receipt_schema":"P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"initial_stage_checkpoint":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","initial_stage_readback":{"git_blob":"1d0153140c2f8a7ccc81f60b15676940241bacf0","bytes":15621,"sha256":"984e973ecb519f9dbd77d6ab95bf17f194c365ad2e2198bded275ae7baa1cae1"},"actual_activation_parent":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","actual_activation_head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"6eda0093252eecf097bf57c3c485dcf58cb415a4","bytes":5163,"sha256":"d1007d39e8db771e404ed644e61b0b1c896b157c761bc7158863757c5288ec4d"},"returned_result":{"record":{"git_blob":"c7a34b0149620e3a5559e646109f2ecacbde48f9","bytes":2853,"sha256":"bdb1eab263269a7c6456525726766bd8303eb44f95fb481aadd56aeec45a5b29"},"path":["result"]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native32/CONTROLLER.py","pin":{"git_blob":"22605bec56631e6ac9ae981ca5787f03f9065f5b","bytes":459619,"sha256":"bef92c3660fafb8df0f489a4fe9dad299fc56f68c5613f0266df60ddf2ce9851"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native32/MANIFEST.json","pin":{"git_blob":"8a511c9a55188572671ac3e2ae59c9829fda797a","bytes":128336,"sha256":"15a981a7d1c1795558c80842b41acb0f2cb37cd37f0a4c72e319e918c10969c9"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native32-once.yml","pin":{"git_blob":"4bdfc1474fecf599e5d8684190ca99d77657bec5","bytes":2733,"sha256":"82ab0918083727b595a7dc61e3c28fb2a01b81b891803c745916d4ae135733e3"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native32/PEER.json","pin":{"git_blob":"b26ea2db439f63155b510e5e55f3c7bd4aa4b3ba","bytes":11969,"sha256":"8f397e7e145015ddc31da57341a371dae0d939b049522acf23799992df09a9e4"}},{"name":"release","path":"research/checkpoints/494839-finite196-native32/ROOT_RELEASE.json","pin":{"git_blob":"6d72c4ad3d1cf3347707560f4184bb85b2757ba8","bytes":9685,"sha256":"756ea72d80bd1205221d101199e90b9ea7cec0929ecb9e593942aef92ef5018d"}}],"activation_absent_required":true},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publisher receipt records invocation 1 and one successful activation. Its embedded result preserves actual parent/head/activation and six completed publisher checks. The exact reviewed publisher checks five immutable canonical files, flat release bindings and absence of ACTIVATE at the actual parent before a non-forced compare-and-swap. CP747 and the actual activation parent remain explicitly identified by their exact records. No publication failure, retry or second publisher call is inferred."},"historical_native31_adoption":{"git_blob":"f92ab72f2dd61309cf85d003b27b35e030a903be","bytes":85916,"sha256":"9bd8675d8aad2e203f9b89c0eea53351820cbc986403bac7e1003d5fb04f9b44"},"prior_native32_observer_history":{"first_invalid":{"history":{"git_blob":"92bbc5fbc31c61a4aeae6340f61d66fa9471d7c7","bytes":5827,"sha256":"bfba3cc6e57be10071e104cc6eb59ecfb1bed7ef6e9b468682f83557b21a3b4b"},"result":{"git_blob":"d60fbdae8f7647daece8a63fbfb855b6df520bb5","bytes":86090,"sha256":"e63d7b6ea25bf14385a0309391a272c4f77b4d91d3d0aef13f0b70de6f344e79"},"receipt":{"git_blob":"08f29c5a72ee7ada48af4ccb4478b8ce32e6ee81","bytes":4699,"sha256":"fae0639b979c8c8c546a27f8a0fe4e0e5e358549e389417a89257ee29c460896"},"entry":{"git_blob":"25a7b3daa7ebb3bb0c506cbb7efb9da41dff7b86","bytes":1058,"sha256":"688cf0e70fc2bf8d22aab6b90703de6e78066c6fb26acca427baf643fbf1274e"},"source":{"git_blob":"9765059fb149d54d93085b53953a9e220f4f9d07","bytes":29366,"sha256":"71249c9426b415085c4f33df31a2855707e6445025d38b5bd5f9d741d841cea9"},"peer":{"git_blob":"ef2aa8ea904c579065024b7c80af312fc55f773c","bytes":2612,"sha256":"b6bf689545b51b928d3bd10aff5fd6f222b7b46f8f3bd1c2a50d23b1c0cd29ea"},"comparisons":874,"findings":12,"actual_observer_invocations":1,"complete_results":1,"valid_results":0},"source":{"git_blob":"c77f20f206d58ec4b0afcf35d291cf9618f9b91b","bytes":29366,"sha256":"5a663df8147fbbe9b186dd2347cefa665780779ab06c7d326762a65528c991d1"},"plan":{"git_blob":"38616150ba21a01c074f9c9174a116c27b3741a1","bytes":365465,"sha256":"f794af40305a5a6bbd861f8943b95bf92ae2e2f9cb092cb6efeca51686d776d7"},"input":{"git_blob":"a6143cb375cb2cf7787790ddc0477abbec9972a7","bytes":43847,"sha256":"2b4074b6719fb2b1ec51bf2576166167a877bea96cc0e859da025d8fdc0d413c"},"peer":{"git_blob":"1967fbaa27adec61e4fe03bbd23eeedb355b07ff","bytes":2307,"sha256":"8ea6039d4542c49f4836e487e6cb1c855dc5911885ce48273f29901112fa22f6"},"valid_result":{"git_blob":"c2da858fb22bb422193cc0dac94e7bf3d51ddf11","bytes":97055,"sha256":"e933e3437e5529527bdf8a60d2766f4c4d687eab5443dee8e7b88acc14398626"},"valid_receipt":{"git_blob":"88c976100f1711043b91ef99aa58205f5a3cccae","bytes":3566,"sha256":"cc4d81eba1bcc0725956b26688a386be1b1b4fd635c038e4bffbc800702e6457"},"valid_entry":{"git_blob":"b02f8308f123675dbdd2d8efc7951e43a784f068","bytes":1324,"sha256":"4618de5ee9befddce35190b7e3ad66ebef5e7cf274c53927f6dfcd19da965a78"},"custody":{"git_blob":"ed762a6e9404b8f261b0fc78ddcadb9e8b844af0","bytes":3826,"sha256":"551f974e628932119abcc826a8cecf50ff8adcd76c2e89d4bd83aa5043c3ae86"},"origin":{"run_id":53238954648,"job_id":164869482307,"head":"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a","stage":"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7","attempt":1,"run_number":1},"repair_inverse":{"git_blob":"f27e7d606a9dee0e36bde6786f999b03626605a0","bytes":62163,"sha256":"8ac2b3594bdedfd70869f281a682d41418f73490fd5197f221a1533f4511c86b"}},"prior_native33_zero_entry_history":{"closure":{"git_blob":"60f517d0702d89b3757e73c0f30b6de0a76525ae","bytes":9172,"sha256":"cadcbd7e593c50ebd97669d3f23c6929bd8d6bbb0f21ed3d1eebe40611aa787d"},"history":{"schema":"P196_NATIVE33_ROOT_ZERO_SOURCE_ENTRY_HISTORY_V1","status":"CLOSED_PRE_NATIVE_CONTROLLER_FAILURE_NO_AUTHORITY_CHANGE","origin":{"run_id":53244583877,"job_id":164887472710,"head":"c7d813152210987f2211b5e3c85e12461c44b8c2","stage":"cd852e5fc8fb3dc24735437fd6c4732e1b4a9be6","attempt":1,"run_number":1},"publisher":{"entry":{"git_blob":"d4082a75720b39811ca9758313562dc27689fd49","bytes":1963,"sha256":"6573788da4a82f744a5424bc02f91065a4d0a59194a74ec0f148b951f34b297f"},"result":{"git_blob":"02b55a1a2619627ee18a85eefdf25e21a90fa262","bytes":349,"sha256":"c7d753fd2697c17bb79fd15497029f163e26225a6b6424408ca9fc16bf6cc7dc"},"receipt":{"git_blob":"d8f0b5f59c3462a7de1cbc72a1275c89e534f81b","bytes":876,"sha256":"02a451fa5799047adb9517f489f948ed2ded645b325321a9753aad95c7d6d952"}},"original":{"result":{"git_blob":"144a30582ac9a233bc6a6929f7ee90ea210e0ba9","bytes":1107,"sha256":"46d4efa74b3ed3f0e4ca99e9754d2b89c462c00d422e4fc7abef461ebd7128a7"},"inventory":{"git_blob":"7caf0eafdbe8ad88e144961933900b07456536fd","bytes":1214,"sha256":"3f7c030a055c6c93c88e53371e91008b9767f2c351081e2a94496596af05e9f7"},"raw_tree":"3083e5cce2d340a4b13cc888a3d1324d480498e7","log":{"git_blob":"f754f9d236244010623ce4d66cda9cc7bccb69a9","bytes":8848,"sha256":"6f2d6e93e2a37ee6078d243e5f50296ec28f11e65b1ee41cb81601dabf46845d"},"log_entry":{"git_blob":"c4957eed4f3d9e0e51775602ca52a7efb0451d4c","bytes":510,"sha256":"b5aa9ce3d284ca585d473ca9c945dd80c88227e313d8088d4655f1332866d042"},"log_receipt":{"git_blob":"781395a27faf51bef5996460d892031f9fafd6c4","bytes":689,"sha256":"da22aab633a0e4f81283d98ebe94f93309bab2698ba896c20700cc64dab6c051"},"files":[{"path":"ACTIVATE.json","pin":{"git_blob":"2b6695e212a5c2af73f8ceb608a621deaed78236","bytes":1247,"sha256":"63154ef85210b71810d73d0f81fe9be3bafa2ae4428041573fda646c33d7c767"}},{"path":"ACTIVATION_CUSTODY.json","pin":{"git_blob":"c56cad2314940fb1c27ed618dd0f18d8e5c5f9ed","bytes":1306,"sha256":"365b8ef72ac8c695ed1294aa65105e3a756b075ee93194b196b57292ac4a93aa"}},{"path":"CONTROLLER_FAILURE.json","pin":{"git_blob":"45221245c21cdacdc23cac6e577b0dd59d255cee","bytes":1066,"sha256":"0fe4efb2b99a7d8cdb0d4786860a24db416d3872f8819e159e84953bd2efbc2f"}}]},"failure":{"automatic_retry_allowed":false,"consumed_markers":[],"error_type":"RuntimeError","message":"First189 complete provider rows literal plus three exact source/type-qualified object rows","traceback":"Traceback (most recent call last):\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3957, in <module>\n    exit_code = main()\n                ^^^^^^\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3811, in main\n    m, providers = validate_inputs()\n                   ^^^^^^^^^^^^^^^^^\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 3513, in validate_inputs\n    require(providers33[\"schema\"] == \"P196_ACTUAL192_QUALIFIED_PROVIDER_TABLE_V1\" and\n  File \"/home/runner/work/_temp/p196-finite196-native33-controller.py\", line 26, in require\n    if not value: raise RuntimeError(message)\n                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^\nRuntimeError: First189 complete provider rows literal plus three exact source/type-qualified object rows\n"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifNineProductiveContraction","source":{"git_blob":"27b7ad77b00fa49c6b3b44d74e212230205d1e51","bytes":32370,"sha256":"3c639d802123f917cdc93bb4d8513a8daea35dc08699dcebaebab15d04df871c"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":1,"module":"P196.OriginalMotifNineLongCapReturnedObstruction","source":{"git_blob":"ba4d892764a25c0f45e9c0b1e5a474a891bc2906","bytes":3891,"sha256":"a340fd108e8613956a8d1ab9e4150631814e09167124b962b930a35228606353"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":2,"module":"P196.OriginalMotifScalarRightPeelObstruction","source":{"git_blob":"507f5a179143870b850e60f6ed736411a47694e4","bytes":5326,"sha256":"83a58fa3495c1b06f58517e8532da30c2c75f9a5d005d9b06bab38972308385c"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":3,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"95f931e38b8907dd483605fd1ab61492a3323811","bytes":23184,"sha256":"aafa5a79a90ba30b5c2495207a38b3bde597d8cd8dfe4f5a46b94faa90b506dc"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false},{"index":4,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"763f5d618b19a896d14ce171aba05cf6829102e8","bytes":9698,"sha256":"d6e33daa77c90dd6de5670ac5e51aa78c10abc643a5f8503ec5e65dd681f6f73"},"status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,"imported_type_invocations":0,"consumed":false}],"execution":{"publisher_invocations":1,"controller_workflow_runs":1,"runtime_install_invocations":0,"prior_provider_compiler_invocations":0,"source_compiler_invocations":0,"imported_type_invocations":0,"original_log_requests":1,"actual_observer_invocations":0,"actual_adopter_invocations":0},"unchanged_authority":{"providers":{"git_blob":"7f32f927023d9216a707089157d6717bcbcc5702","bytes":904918,"sha256":"976500d6f7da63d3c8f144ac96589d61c67a0e4fa1b81712c4824d8a73e39fc0"},"current":{"git_blob":"ab0498133771babb3e7d6b86ed26e20ef0a2606b","bytes":57539,"sha256":"065c9754142d6cdcd7cf3b324c0da20706c0b9b66f4419526f50be67c8c4ccf9"},"adoption":{"git_blob":"e191f729c0288be5db6088278b9d73318d67f1d7","bytes":93965,"sha256":"e0ecca6ced092c49fb29bf8fc6513d75a694cc5c2be4b73b4612b8ddac3a50d3"},"ratification":{"git_blob":"0df945e34d692a437cacb3e0ea41e343b8fe9a48","bytes":33099,"sha256":"0e096c2007ba05bbc7a122be06a7402b9b5fabccb241ea134b2c5c032a3009d4"},"object_bytes":103566304,"provider_count":192,"source_identity_count":1125},"new_adoption_created":false,"comparisons":14,"mismatches":0,"checks":[{"name":"actual original run and head","ok":true},{"name":"actual three-member inventory","ok":true},{"name":"whole exact original files","ok":true},{"name":"raw tree exactly original inventory","ok":true},{"name":"activation full value preserved under canonical serialization","ok":true},{"name":"original consumed markers empty","ok":true},{"name":"failure exact validation branch","ok":true},{"name":"validation before runtime, object restore and source loop","ok":true},{"name":"all fixed five source identities remain outside consumed1125","ok":true},{"name":"actual original-log request once","ok":true},{"name":"actual publisher once","ok":true},{"name":"existing authority exact unchanged","ok":true},{"name":"actual outer key differs from failed controller","ok":true},{"name":"no restored binary or source output in actual preserved inventory","ok":true}],"repair_obligation":"Correct only the erroneous outer prior185 key to actual prior189 in a fresh controller route; preserve nested historical prior185. The five untouched source bytes remain eligible for their first actual source entries. Native33 is closed and must never be replayed.","mathematical_status":"No new Lean result. Original196 and unrestricted original all-N DFA remain open."}},"actual_metadata_prefix":"research/checkpoints/494839-finite196-native38/","prior_native34_ratification":{"git_blob":"f2335638e6efdea803cab5cdc39f8da62b1a8e40","bytes":24306,"sha256":"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d"},"prior_native34_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"valid_results":1,"original_job_log_requests":1},"prior_native34_data_adopter_history":{"entry":{"git_blob":"31eb648892d48e23111a5747ca747c3cbe8ea97e","bytes":1486,"sha256":"835b0f2d94cafc3151195a7e2f4936e94125288effce9ab9f86e814120015eae"},"result":{"git_blob":"1bde0f1e2b545fd26981f99394c5350dac6fc4bf","bytes":2424651,"sha256":"4d4f9290370270800ca584c2befb081d2301ab3ba49a5850183c12bfe5db77dc"},"receipt":{"git_blob":"a83c4d29f26b72781e37697b39f4a6bd774fb3de","bytes":2044,"sha256":"c423dead7da41d8b2f0ed3a0a2ec57e44004aca654a5c12df90080f236d9144b"},"Root_peer":{"git_blob":"5700dee5ec3ecdbc5e3e2b704386dc7d2e0f898d","bytes":2098,"sha256":"48d9f2ecc9631a9ab4cabd9d9aad40a02317e0d64fa2470903868c10a0d526d4"},"actual_invocations":1,"complete_results":1,"distinct_results":1},"prior_native34_publication_history":{"publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"8629cc8059ed8a2587245a80100f75c7d5240130","bytes":875,"sha256":"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a"},"publisher_entry":{"git_blob":"6fca13cb5433571fcfefd6edcc31e456fc851d36","bytes":988,"sha256":"1ad717d8ae40c48f8c9e360b96e91abc7bf3b7e20c19f693822a9d61f0c1d839"},"actual_receipt_schema":"P196_NATIVE34_ACTUAL_PUBLISHER_RECEIPT_V1","publication_result":{"record":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"path":[]},"publication_result_reference":{"record":{"git_blob":"8629cc8059ed8a2587245a80100f75c7d5240130","bytes":875,"sha256":"e0338a0a65993184724f8e11f4b72e2b0c3402cb959257960bf3fe7458b5c07a"},"path":["result"]},"initial_stage_checkpoint":"fb8455d7c41cab45537f9f031881cf66c4e1accc","initial_stage_readback":{"git_blob":"c1cac16bc79c10aeba33aeef2674b29bd13a62be","bytes":18105,"sha256":"c7d5a2beb548fc00f884491f3dfa26f5c53806989e6471bed7036be3f24be0b1"},"actual_activation_parent":"086d7eb2d3838f3eadda07e191a174e11d95ced2","actual_activation_head":"f472c69bb9c5b7dcae47317c86b0e300b89ef399","successful_publisher_checks":6,"automatic_retry":false,"parent_preflight_basis":{"publisher":{"git_blob":"5b54da48c35331876f808941b5f231bb3432771c","bytes":5163,"sha256":"2a16b0a61bea5cab9ede659a41e7f35fbb7340f913db0a41dffe82e9df9f89cf"},"returned_result":{"record":{"git_blob":"f8e8a9b6dc37976effa604997f02277293cdcd34","bytes":349,"sha256":"d2ec6eaf0e3351d34887101358cae9e53f758c9c5281086b97ef9c6a964b41ef"},"path":[]},"successful_checks":6,"required_files":[{"name":"controller","path":"research/checkpoints/494839-finite196-native34/CONTROLLER.py","pin":{"git_blob":"1e533506d333e09948666d9e3d199bd854fd41f0","bytes":536747,"sha256":"3625df53b9c3dbf8cab085f56e2382c67c2a8efa8bee689f3186c4a757086fce"}},{"name":"manifest","path":"research/checkpoints/494839-finite196-native34/MANIFEST.json","pin":{"git_blob":"5d9e5b5ca31474473e1a1d3a9e80b4b496be3c10","bytes":136737,"sha256":"c9f2c9d70012b5b24fb6ebc58d9ce2fce99f133efcd44db074aa2f76cba1b4a6"}},{"name":"workflow","path":".github/workflows/research-494839-finite196-native34-once.yml","pin":{"git_blob":"0458ea6dd30b754c68e7cf8859b20532139dc551","bytes":2733,"sha256":"4f2ec74cd9a753c9a9970439e8cb8884a5bffbeeb08f1be720010b0ed897c272"}},{"name":"peer","path":"research/checkpoints/494839-finite196-native34/PEER.json","pin":{"git_blob":"5ca340b74961c52ab8b4418876292a70a8d29175","bytes":4422,"sha256":"e8bd87aeff2489be368b3d94f00b249dd794be4cabd6f2b33ef8faef0879e2cd"}},{"name":"release","path":"research/checkpoints/494839-finite196-native34/ROOT_RELEASE.json","pin":{"git_blob":"bbfccc954bee12e430ad0c1535fa01aff23b0539","bytes":2999,"sha256":"12cece195f53b780f0185fe403d767dd1f6ae8c313d9beede4afd467c82166e0"}}],"activation_absent_required":true,"raw_parent_check_rows_retained":false},"origin_basis":"Root-supplied original registration; the actual observer independently compares complete original run/jobs bytes to the fixed expected identities.","qualification":"Root's exact publication receipt records one publisher invocation and one successful activation. Its result is a separately saved immutable record, joined by the full pin in receipt.result. That full result preserves actual parent, head, activation and six completed checks. The exact reviewed publisher requires five immutable canonical files, flat release bindings and absent ACTIVATE at the actual parent before a non-forced compare-and-swap. All five files are also present in the whole initial staged checkpoint readback. The initial staging commit and the later actual activation parent are retained as distinct exact identities; the successful publisher performed the same five complete immutable-file checks and the absent-activation check at its actual parent. This receipt does not retain individual parent-check rows; none are fabricated. No failure, retry or second publisher call is inferred."},"prior_native35_zero_entry_history":{"closure":{"git_blob":"773964ada8cb1d8f6d737b7d52c807f2ef30ab50","bytes":11155,"sha256":"143372c6e564480d08a90fcc3f468e1cc085a646bddc417862e21fb95a845fcb"},"history":{"schema":"P196_NATIVE35_ROOT_ZERO_ENTRY_CLOSURE_V1","status":"ROOT_CLOSED_ORIGINAL_PARSE_FAILURE_ZERO_SOURCE_ENTRY","origin":{"run_id":53253813352,"job_id":164916941478,"head":"fa4bf094ca0f1810e5234c7949218b627f57faf1","stage":"cb110040087b1bf74963f7cd925877afa402877b","attempt":1,"run_number":1},"controller":{"git_blob":"c89f1f96aa951ae50c89f5de7330083b3dde539a","bytes":603432,"sha256":"bffa13c4353c4b42278b82e1d2e27fb2da64aeadc8794759540eba43629864e4"},"manifest":{"git_blob":"3fba4c9cbbd50a7f470f47accdddd4205f682221","bytes":155923,"sha256":"39f51317cff458378176ac0b4d0628ce59d890988b8f240bfa2709030f207a7f"},"workflow":{"git_blob":"52f12e683c95eb859f11cd34f8ae8ad932c77af5","bytes":2733,"sha256":"e6d267a06be22680c0602d27cbd777a6dfecda11ca347bc6823b54261335ba38"},"publisher_entry":{"git_blob":"6170f7333145b143cc549a6342cd260ddd789075","bytes":1684,"sha256":"554047a190ae29a37a6b4b00df638a9de4afedb9ddc8ae8bfcaa6a1e0ad8564b"},"publisher_result":{"git_blob":"783f860a617437aec5bbeaf7ad1b370da1028c2d","bytes":349,"sha256":"1d819a8da19a05f64cd83997dde19a1c2c3596e9f498a2d2797a4d41ccfae2d5"},"publisher_receipt":{"git_blob":"af71a596dc0fb98b88e5c81c6ab8f83e5a00ca25","bytes":798,"sha256":"0bb1a9a23fd7235acb7ea50fb894163bcd5464108670281920496ea2855b948c"},"activation":{"git_blob":"3c5946e57dc4287d46d2ab9f8f4d1723474b5bb5","bytes":1247,"sha256":"0626daa7938bd219d7eec7684f4953ff9e165c881d11ee32ce9a17c79c019d67"},"Root_peer":{"git_blob":"d8456cae016bbd1839bd666f5f9b338951b5864b","bytes":2493,"sha256":"cbb716364f6c7df0bd9f9c55a28c0e3ff91c19b815362ea485acd4216dbf185e"},"Root_release":{"git_blob":"6484ddb0977d8239d3b7fe2978b0bf887dc0d9f4","bytes":2330,"sha256":"9e696c9e48c1f7e376e6a0e6d5e1437aeabce6b26ca23d89ebc65573abb9ebfb"},"stage_checkpoint":{"commit":"09db1be61660184d02b40b3dc78e54c1df7ef91d","tree":"dba07c7759240fa6ecb3c1eb6488f0fe0df9a323","parent":"553f5bcbc126e4762080750edfaa46d8558c6eba","paths":124,"attempt":1},"stage_readback":{"git_blob":"5694d6c77ba7352d7185bf1779400612082d324b","bytes":24914,"sha256":"dd0809f41eafc6b5eed0c21320e74b9bbc855a26b4bf2f3612ff3d7453d060ad"},"failure":{"git_blob":"a2cd8bbe2bb049d470e0c3fbabf6599c3e9f6e00","bytes":1728,"sha256":"77b34d167bc9372ae74dd7f291ab024de48d1cd9394779157402a59d23db7d2c"},"original_log":{"git_blob":"b2e2f9611619f7e0752234a2dac8b3749409da03","bytes":6714,"sha256":"14a908a15c9c03af14e78a9df8f16dd5e22932852d30188dc56035840e22144c"},"original_log_entry":{"git_blob":"cb3d592f34d0e00db5b278d50cd4c13494f2d020","bytes":343,"sha256":"c36d5de65e8151fe22192bb43dfe1540855136f0fa8e8cc3f9e4ed88d6a02a8e"},"original_log_receipt":{"git_blob":"999c490d594ccf6bc985dff00d62c6da84752a4d","bytes":733,"sha256":"24aa4a902df0f58ee6b8a5ab21ae0166473df74207ac7a789fd10f8a13ccbbf8"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifScalarMinimumStockReset","source":{"git_blob":"4286866b144b40aa3a6bee4e8eaff28c57918ef8","bytes":31331,"sha256":"585e2723860ca91a1ac443511a2e029199d947cbc84c54882bf59073a84b38c8"},"driver":{"git_blob":"12595008b0a4c6cea6c1428755853e732e381ae4","bytes":1297,"sha256":"e610c6414245cf794300702f3c012e2768178272816ef035072b13c091ad3e0e"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":1,"module":"P196.OriginalMotifScalarMinimumStockNormalization","source":{"git_blob":"09508d9cef59830f9196bf6f8c7c64751864ef4d","bytes":25667,"sha256":"4cd4ed0acaf28f58c55e45abe9f893ef43908ee0f72150f990904bdb4c08528d"},"driver":{"git_blob":"64349b32767ffb20ce0e9b8b22f01a816cf3bbe7","bytes":1961,"sha256":"c15796490d351bc63aa3975fcd9740e1de763e7d1e11505a0296eb79924b71f7"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":2,"module":"P196.OriginalMotifNinePrefixBoundary","source":{"git_blob":"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77","bytes":27476,"sha256":"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785"},"driver":{"git_blob":"1680fa3ed904240485361266e533235039d42efa","bytes":1733,"sha256":"15ba38a3e6e77d4a9a738aceae2fded7ef2d6333b35830933c5454b25a878427"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":3,"module":"P196.OriginalMotifNineCapWindow","source":{"git_blob":"79471d27c1ffc183b5772b119012d9e4a9804da4","bytes":14008,"sha256":"472cb29299ae1df2f1a7482acbe478ebb10f039ef9282692acde1738d15fa570"},"driver":{"git_blob":"de0ee556bc9794630d1d913fd41e5defd6613968","bytes":3016,"sha256":"07f78679612ae1c44f809b769758366332b2c0532c5f352b213d3919b4d057d7"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":4,"module":"P196.OriginalMotifScalarNonresetAnchor","source":{"git_blob":"c102939a922236f76aabd3906d6cb5fc5ded2a79","bytes":18045,"sha256":"a4e25137adfc0e60f9cafcf345881e25e423c472cf63c1342b386361e9e356ab"},"driver":{"git_blob":"62dc05489af977ca20ebc46eb8dd8e8e0845c3bb","bytes":1409,"sha256":"4f3b3bd2de3b181de1a4577d8f55a02547f603c81a0ef0b2e7a4272cc9c51df8"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":5,"module":"P196.OriginalMotifScalarTwoPrefixObstruction","source":{"git_blob":"86dda912dbaba1bce65862cd6bda4451515cbeef","bytes":16554,"sha256":"574ab8c83ae252c58ce6e522fc2ccbb8b76a64b7c11391a9e92cc840c7df939c"},"driver":{"git_blob":"f59eae67552280e69e6b06cd8b05cde0f940b557","bytes":1420,"sha256":"3006da05a2f3349cd8b74d7e673631cf2cbfa77aeef55e63dff1c22bb177df76"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":6,"module":"P196.OriginalMotifNineCapWindowReset","source":{"git_blob":"f4d077dc7ea489a214806c4676fa45fba50aa056","bytes":5478,"sha256":"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c"},"driver":{"git_blob":"3cc5ba1db506ae8611c8ca8be92620385214a702","bytes":2367,"sha256":"4c6fc0e6dff4f19756cb823cab7eda97dec3cdb97f48773b907cfdd30afbbf40"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":7,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"9865c99f75564f125363d54e661603fefaa32609","bytes":25108,"sha256":"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224"},"driver":{"git_blob":"1bf8474db2c9ea86f59fe992d0fcc6e38d21a708","bytes":2034,"sha256":"b733171daad13bf37c9b38554ab278812f5711ee13b3933362af7ad1b3986761"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false},{"index":8,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"cbab3518f902009c8cbea692bb6b93ccce4345a1","bytes":9868,"sha256":"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c"},"driver":{"git_blob":"933148ff42615f5e85a187e726544cbb8db2ec9c","bytes":2165,"sha256":"ae807693b22444cb0100f83e2fcb9f47856904f13ba1819deb405e746beb682f"},"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE","consumed":false}],"counts":{"selected_sources":9,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"proven_unentered_sources":9,"unresolved_sources":0,"provider_restore_invocations":0,"runtime_install_invocations":0},"unchanged_authority":{"providers":{"git_blob":"c440817a18a48edc104b80ad1e46a1a5bb7876d4","bytes":922424,"sha256":"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726"},"current":{"git_blob":"8d49f36a94befa61ec1b9ee963a1f650aff904fb","bytes":57393,"sha256":"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b"},"ratification":{"git_blob":"f2335638e6efdea803cab5cdc39f8da62b1a8e40","bytes":24306,"sha256":"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d"}},"execution":{"publisher_invocations":1,"actual_native_job_activations":1,"controller_successful_execution":0,"source":0,"type":0,"provider":0,"runtime":0,"original_job_log_requests":1,"observer_invocations":0,"adopter_invocations":0,"prior_source_replays":0},"closed_routes":["native35 publisher","native35 original job log","native35 actual run"],"uninvoked_observer_preparation":{"source":{"git_blob":"2b0fb462a2ba48af39ee18f03cc39beeead94dea","bytes":29366,"sha256":"b26d5f04abc7acc11411b600bb267d989d8b5477d3ad8fd5cad5f6916852c3c1"},"plan":{"git_blob":"875299a3683815a3dda9e26a2a03e71e0b98e670","bytes":500823,"sha256":"bf8581aefa8be9508b0a28337027cb9b1840e59166e30783ed086306eedf0065"},"API":{"git_blob":"36de687c179f9b1e9db0a308208e7a6855243822","bytes":5264,"sha256":"aca70a9f0a4318b9f28861b89e73bfd059a84ca1619549ccbbe11ebc6ba96b71"},"map":{"git_blob":"f0441fd81bdba205ccdeaa034bb6f39181ab784c","bytes":4022,"sha256":"05673af7e38472a992bf6c2322a27746dd7aab5f4fd35663d18e7ce3abc4ea7f"},"append":{"git_blob":"f9fac1f863b6bce3da0a9e756192f3930135f775","bytes":1204,"sha256":"a63700eb1eafb82f2431834446b70e4dae6cc2bfdf44d98fc645080ade294c40"},"status":"STATIC_UNBOUND_UNINVOKED"},"qualification":"All nine exact source identities remain fresh. Same source/type data may enter a separately reviewed repaired successor, with measured controller quote repair and original35 failure retained. This record changes neither actual195 providers nor current1130.","original196":"OPEN","unrestricted_all_N_DFA":"OPEN","findings":[]},"new_adoption_created":false,"observer_invoked":false,"adopter_invoked":false},"prior_native36_zero_entry_history":{"closure":{"git_blob":"2c45c2371ca4edc636744b5061ccd5b1e0d7cba4","bytes":12697,"sha256":"d6860e339a326f2c2f7d2a0abb26097fb6602b2f36cfeaa1c6be200eae830d90"},"history":{"schema":"P196_NATIVE36_ROOT_ZERO_ENTRY_CLOSURE_V1","status":"ROOT_CLOSED_ORIGINAL_INPUT_VALIDATION_FAILURE_ZERO_SOURCE_ENTRY","origin":{"run_id":53255552287,"job_id":164922483606,"head":"ad7efccacf3db3fcf4703e0203d4e2b65eaad4f2","stage":"774bb783bda9613c1aa33c860c489ea584baaa11","attempt":1,"run_number":1},"controller":{"git_blob":"5777c99887759199a13e8719143af0bec197bce7","bytes":619345,"sha256":"95c23ed9cb8b3436c43d9e0b147d29d18a01e648d7d6f1c2a2471c0733d58fc8"},"manifest":{"git_blob":"ac905541e82e3de66b5da22e2ff3c345ecdd8b98","bytes":171064,"sha256":"de866295cbbb3f13457827c0b05017b793e3e7d4a7e860f1bfc176c4199d1d65"},"workflow":{"git_blob":"12ae7a531392488ac8cf02d4f38a9be41bf76e61","bytes":3114,"sha256":"0c573b2d6087d61f62971d0fba00a4e3110eb7ab41395ae119990a34bd3cd9a8"},"publisher_entry":{"git_blob":"102f75e4eff5cc06982dd204d34e587e412f6c43","bytes":1815,"sha256":"8fb383ce47ce9ac923d53e7d44706f3d0380a362df3555c043393480b8d3c7c0"},"publisher_result":{"git_blob":"ff3bb19324a2b75a734531a41d11ab98e5f718ab","bytes":349,"sha256":"6afcbdce85c5714e7db10b1ec45cd22bbcf4cf6cf0480c8404517765c39ec726"},"publisher_receipt":{"git_blob":"e4cc235d73599bafa9c8501c479abde3ee57e4e1","bytes":789,"sha256":"4afef99a2b0e8bc7562b32d3b462127a9b8eb03b932b5b78b32b3dc2154f1df4"},"activation":{"bytes":1247,"git_blob":"215d5d159bc6f15dbd217d413d0ba4abae06967f","sha256":"540be3f4da9882d8ccc30ad5beb4876d6973d70646c4567591410ec04c8e3629"},"Root_peer":{"git_blob":"455507769e38f08668d5eb48e7fc90e689fdf10f","bytes":3351,"sha256":"53759f24ae51b788fe9a60c15a839d02b862481262820c0590a68d820b29ad82"},"Root_release":{"git_blob":"c338e38056eed3251771dfc9dd4161a6b40cfd81","bytes":2761,"sha256":"14bc37a39cf5f0863c71465432829c5d4ebeb214e120d53a62774ece4ba28552"},"stage_checkpoint":{"commit":"774bb783bda9613c1aa33c860c489ea584baaa11","tree":"e250c9d511ce732a1f2ec9bada8e4f0d0c64c72b","parent":"b4cc7ee9ff554f74e436a529a2e45ff4e0597bd9","paths":90,"attempt":1},"stage_readback":{"git_blob":"192117ba9add27b42f1f0b01bafe9085cce86375","bytes":16939,"sha256":"51abf3d32d51f1eca168362d823b2f92f444e1257b302888af096699c63b9234"},"original_log":{"git_blob":"a50250be472cc07c1689d0cd02773f33553deefa","bytes":9674,"sha256":"de91e0be9b6381419c54f666f443b75a94c6b790ff2b8d03a4c28950092d8d3e"},"original_log_entry":{"git_blob":"3ec77744d83e22d8415d71a391f61f86198f9eb3","bytes":302,"sha256":"c7f6d7f226a60720c3f886bbe134183714006454ee2021880c732e973431839a"},"original_log_receipt":{"git_blob":"20f7fb8691081838be1b4dfe48d0c5cdc581f617","bytes":733,"sha256":"81ea78c9a99f120d467f9ba1b66c6931e1d66f639d9d1515906e9632542049cf"},"original_result":{"git_blob":"8825d117f21d7088c04cb40275524dfe46e3fe09","bytes":1107,"sha256":"a56bf8656e165090d6e96f197f7128670bf5dbe62d7580217db492f45102484b"},"original_inventory":{"git_blob":"d9f71c9bd6146ebcbb8a0ccde7c5610d731c47e2","bytes":1214,"sha256":"f1d41deee6c37e87b75b19b779960df0d181928dba55829d1c63b5fcdea7b1d1"},"raw_tree":"7c38a0a055f6719d99fcb193d687232de7098ef1","original_members":[{"path":"ACTIVATE.json","pin":{"git_blob":"c00c1e363e4a278120fed364b272b2b9e17d0d74","bytes":1247,"sha256":"0b445ae823ab3017fd5f0c8492ca7ee6da1ade8c79f6a98c259e93b098499206"}},{"path":"ACTIVATION_CUSTODY.json","pin":{"git_blob":"65c0cdbd07425fea78bc6b98861c46627337041c","bytes":1306,"sha256":"c6083da116e9c26e0fdb2528434fa24a1c6795fc24ab663da6704f5bb8a4e4ee"}},{"path":"CONTROLLER_FAILURE.json","pin":{"git_blob":"3488976f8e31e271241ceb32a53b76ed18705d2b","bytes":3394,"sha256":"304d4161d7f0be8c014bfcfbe90c32fc8b202309d5d2f15a00dcf252c6dd234e"}}],"member_readback":{"git_blob":"af6d032978bf3668394a8dfcb45d50000acb187f","bytes":2285,"sha256":"e11b91f187b7918b0cf0337c5a8c0040d5ae979d584f9d9eb8a6a528cd6d17dc"},"original_failure":{"git_blob":"3488976f8e31e271241ceb32a53b76ed18705d2b","bytes":3394,"sha256":"304d4161d7f0be8c014bfcfbe90c32fc8b202309d5d2f15a00dcf252c6dd234e"},"failure_classification":{"stage":"validate_inputs","message":"Exact one completed valid current observation; genuine whole current-byte candidate partition","consumed_markers":[],"source_vs_result_binding":{"manifest_field":"baseline.native34_observer","actual":{"git_blob":"4c46e3265afcf10e7d2c76f8a5bb8385cf2ba326","bytes":89131,"sha256":"41c468f0b67332ca60a7e734e2f9228b22cf1f49e7ed7e41056f97c4a07ec22f"},"required_source_git_blob":"757c039a5c77f2fa96421f462982375c402f8d4f"},"call_order":"validation failed before write preflight, restore_qualified, install_runtime, source loop, or type audit; CURRENT_MANIFEST assignment is last in validate_inputs and was not reached"},"source_dispositions":[{"index":0,"module":"P196.OriginalMotifScalarMinimumStockReset","source":{"git_blob":"4286866b144b40aa3a6bee4e8eaff28c57918ef8","bytes":31331,"sha256":"585e2723860ca91a1ac443511a2e029199d947cbc84c54882bf59073a84b38c8"},"driver":{"git_blob":"12595008b0a4c6cea6c1428755853e732e381ae4","bytes":1297,"sha256":"e610c6414245cf794300702f3c012e2768178272816ef035072b13c091ad3e0e"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":1,"module":"P196.OriginalMotifScalarMinimumStockNormalization","source":{"git_blob":"09508d9cef59830f9196bf6f8c7c64751864ef4d","bytes":25667,"sha256":"4cd4ed0acaf28f58c55e45abe9f893ef43908ee0f72150f990904bdb4c08528d"},"driver":{"git_blob":"64349b32767ffb20ce0e9b8b22f01a816cf3bbe7","bytes":1961,"sha256":"c15796490d351bc63aa3975fcd9740e1de763e7d1e11505a0296eb79924b71f7"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":2,"module":"P196.OriginalMotifNinePrefixBoundary","source":{"git_blob":"09576e7c16ec294bf1f32b8fc8512cb8a0a65d77","bytes":27476,"sha256":"036c9d34417cac2f0b7eba3a12fdb3e362edc470f48c864df89c66a6fbee7785"},"driver":{"git_blob":"1680fa3ed904240485361266e533235039d42efa","bytes":1733,"sha256":"15ba38a3e6e77d4a9a738aceae2fded7ef2d6333b35830933c5454b25a878427"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":3,"module":"P196.OriginalMotifNineCapWindow","source":{"git_blob":"79471d27c1ffc183b5772b119012d9e4a9804da4","bytes":14008,"sha256":"472cb29299ae1df2f1a7482acbe478ebb10f039ef9282692acde1738d15fa570"},"driver":{"git_blob":"de0ee556bc9794630d1d913fd41e5defd6613968","bytes":3016,"sha256":"07f78679612ae1c44f809b769758366332b2c0532c5f352b213d3919b4d057d7"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":4,"module":"P196.OriginalMotifScalarNonresetAnchor","source":{"git_blob":"c102939a922236f76aabd3906d6cb5fc5ded2a79","bytes":18045,"sha256":"a4e25137adfc0e60f9cafcf345881e25e423c472cf63c1342b386361e9e356ab"},"driver":{"git_blob":"62dc05489af977ca20ebc46eb8dd8e8e0845c3bb","bytes":1409,"sha256":"4f3b3bd2de3b181de1a4577d8f55a02547f603c81a0ef0b2e7a4272cc9c51df8"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":5,"module":"P196.OriginalMotifScalarTwoPrefixObstruction","source":{"git_blob":"86dda912dbaba1bce65862cd6bda4451515cbeef","bytes":16554,"sha256":"574ab8c83ae252c58ce6e522fc2ccbb8b76a64b7c11391a9e92cc840c7df939c"},"driver":{"git_blob":"f59eae67552280e69e6b06cd8b05cde0f940b557","bytes":1420,"sha256":"3006da05a2f3349cd8b74d7e673631cf2cbfa77aeef55e63dff1c22bb177df76"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":6,"module":"P196.OriginalMotifNineCapWindowReset","source":{"git_blob":"f4d077dc7ea489a214806c4676fa45fba50aa056","bytes":5478,"sha256":"6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c"},"driver":{"git_blob":"3cc5ba1db506ae8611c8ca8be92620385214a702","bytes":2367,"sha256":"4c6fc0e6dff4f19756cb823cab7eda97dec3cdb97f48773b907cfdd30afbbf40"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":7,"module":"P196.OriginalMotifNineInwardDrift","source":{"git_blob":"9865c99f75564f125363d54e661603fefaa32609","bytes":25108,"sha256":"b9e2465c24bbeaf48582bf1bd119beb32a5c45e63125213cde4d003d158b5224"},"driver":{"git_blob":"1bf8474db2c9ea86f59fe992d0fcc6e38d21a708","bytes":2034,"sha256":"b733171daad13bf37c9b38554ab278812f5711ee13b3933362af7ad1b3986761"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false},{"index":8,"module":"P196.OriginalMotifNineAnchorTransition","source":{"git_blob":"cbab3518f902009c8cbea692bb6b93ccce4345a1","bytes":9868,"sha256":"708650fe267cba065ad049a40412c9ca89d6d9d6b7f04d8a118c37396bc3dd2c"},"driver":{"git_blob":"933148ff42615f5e85a187e726544cbb8db2ec9c","bytes":2165,"sha256":"ae807693b22444cb0100f83e2fcb9f47856904f13ba1819deb405e746beb682f"},"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":false}],"counts":{"selected_sources":9,"consumed_sources":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"admitted_sources":0,"rejected_sources":0,"proven_unentered_sources":9,"unresolved_sources":0,"provider_restore_invocations":0,"runtime_install_invocations":0},"unchanged_authority":{"providers":{"git_blob":"c440817a18a48edc104b80ad1e46a1a5bb7876d4","bytes":922424,"sha256":"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726"},"current":{"git_blob":"8d49f36a94befa61ec1b9ee963a1f650aff904fb","bytes":57393,"sha256":"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b"},"ratification":{"git_blob":"f2335638e6efdea803cab5cdc39f8da62b1a8e40","bytes":24306,"sha256":"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d"}},"execution":{"publisher_invocations":1,"actual_native_job_activations":1,"controller_invocations":1,"controller_successful_execution":0,"source":0,"type":0,"provider":0,"runtime":0,"original_job_log_requests":1,"observer_invocations":0,"adopter_invocations":0,"prior_source_replays":0},"closed_routes":["native36 publisher","native36 original job log","native36 actual run"],"uninvoked_observer_preparation":{"source_git_blob":"cc022362147c273851ade5555aae2abc5d8638a7","plan_git_blob":"5181a5e0ed980d3ca53df5015e9661d3a075106c","status":"STATIC_UNBOUND_UNINVOKED"},"qualification":"All nine exact source identities remain fresh. Same source/type data may enter a separately reviewed repaired successor after real data-only evaluation of the complete validate_inputs body. The original36 three members, result, inventory and log remain literal. No normal batch observer or adopter is invoked because no source or type process entered. Actual195/current1130 unchanged.","original196":"OPEN","unrestricted_all_N_DFA":"OPEN","findings":[]},"new_adoption_created":false,"observer_invoked":false,"adopter_invoked":false},"historical_native34_input":{"git_blob":"2ee00e5300135040b2f7e857eebf4f8a83f4ae94","bytes":4086092,"sha256":"ca8008c83d8919b506ec3770fec60d5c88929244d2efc000eec1838976e880c5"},"historical_native34_source":{"git_blob":"4f3f01d1ef4a4c5c62c18330d0371207e8f8c7ea","bytes":160985,"sha256":"4e5fd802f8bc1cdefa82219bc1aad3313b6c09b21665f83e931457dbcbef02e4"},"historical_native34_receipt":{"git_blob":"a83c4d29f26b72781e37697b39f4a6bd774fb3de","bytes":2044,"sha256":"c423dead7da41d8b2f0ed3a0a2ec57e44004aca654a5c12df90080f236d9144b"},"historical_native34_result":{"git_blob":"1bde0f1e2b545fd26981f99394c5350dac6fc4bf","bytes":2424651,"sha256":"4d4f9290370270800ca584c2befb081d2301ab3ba49a5850183c12bfe5db77dc"},"historical_native34_entry":{"git_blob":"31eb648892d48e23111a5747ca747c3cbe8ea97e","bytes":1486,"sha256":"835b0f2d94cafc3151195a7e2f4936e94125288effce9ab9f86e814120015eae"},"historical_native34_peer":{"git_blob":"5700dee5ec3ecdbc5e3e2b704386dc7d2e0f898d","bytes":2098,"sha256":"48d9f2ecc9631a9ab4cabd9d9aad40a02317e0d64fa2470903868c10a0d526d4"},"actual_companion_checkpoint":{"commit":"af15ed7076c89708a4375eb8f1eeeb33073da964","tree":"22c32f85052e2f6f9ac5af27b2511dcd3a4de8fb","parent":"96ce54285471d7cf05383d934220c0089052bbaa","paths":128},"actual_complete_validation_preflight":{"checker":{"git_blob":"7f95d310cd158f7b22ca43396bb70e9f56bef589","bytes":22305,"sha256":"1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"},"input":{"git_blob":"86a48d8e508822a54a37ccdf46a375184d394393","bytes":102648,"sha256":"cf66269328927b00750018eab2305cc39e9894b41b68159e5376dd984ea669e6"},"interface":{"git_blob":"d0331e3f9c7984f2e7b9e78b1442f17d8768d340","bytes":3551,"sha256":"042c34f5b91e778d23d077c60a71223bec7039dfff741d1361d2054b4048ee62"},"result":{"git_blob":"09d2a33b8adc11eec4f326624828087ebeae6dc2","bytes":364130,"sha256":"6b1da39d396cb956f54835584634e5bf1297a8950945398a9768339374ff2870"},"receipt":{"git_blob":"62cc0fac2e49dc6f2b73233f09323adf935c568e","bytes":2705,"sha256":"508c0544a778ad0dd5a940397a705ae17c76de5d4b30c4993bb53c8e678a4dfc"},"envelope":{"git_blob":"28be2f2f145cecbedee0217ebadef6dae96d11a2","bytes":1588,"sha256":"c6ef6ced7bace03f88725c8046493f2075cda44d3a554014095123591f93224b"},"status":"PASS_COMPLETE_PINNED_VALIDATION","documents":334,"bytes":38285113,"case":"fresh_native38_custody_repair_full_validation","actual_helper_invocations":1,"extracted_validate_inputs_invocations":1,"original_gate_log_requests":1,"failed_or_unvisited_sites":0,"network_adapter_calls":0,"controller_main_invocations":0,"Lean_invocations":0,"provider_restores":0,"runtime_installs":0,"not_the_current_native_origin":true,"gate_route":"CLOSED_NO_REENTRY","previous_closed_failed_attempt":{"checker":{"git_blob":"7f95d310cd158f7b22ca43396bb70e9f56bef589","bytes":22305,"sha256":"1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"},"input":{"git_blob":"ff61b08f51f8997b34d14cd126dc3a5f4edb638f","bytes":100936,"sha256":"16dbf54da0701723ed6f65a5164bd83d1fa5aa1c72d1d0586f80290371ff35d9"},"result":{"git_blob":"42ac2c95ae7d314836b2a7990b1c8ee63cc59648","bytes":266338,"sha256":"60c1cc444e59f3968dea9bd91c8611bc1421bbf79f427a953c63e734045d9632"},"envelope":{"git_blob":"4e1b5c6a935153a8b6098b888597f1545b3cdeb5","bytes":1581,"sha256":"cc3e2e6023e76baf8a8abbc80a1243e958dd5b42cdad013ac9fea92cf3bd2c72"},"original_log_entry":{"git_blob":"ef08708456e9f29093d562402ab9a5a0ec8dc617","bytes":295,"sha256":"422a10028820b2f8c808e674aa25d1ed73d8b6ea13ceb2f9696745baed786cb9"},"origin":{"run_id":53263330568,"job_id":164947101509,"head":"7c5ed42c86e33000d5fe5dcb005adbfaad32d142","attempt":1,"run_number":1},"status":"INVALID_FULL_VALIDATION_EVIDENCE","require_evaluations":2008,"unvisited_require_sites":23,"failure":"Exact current custody selectors bind original bytes and sole original log","actual_data_only_invocations":1,"source_type_provider_runtime_invocations":0,"route":"CLOSED_NO_REENTRY","receipt":{"git_blob":"22e64f968baa20bdad52bee080a17a42f66fe664","bytes":3070,"sha256":"cd6bb5762e6f32f2e21a6dd0808ef1e0e53e7426ca0024e4a54905a3c355bfa0"}},"exact_current_controller":{"git_blob":"aaa13a5c341e06f18dccea4ea6a696ebca93dd35","bytes":724292,"sha256":"c54ef78a30b9e8acee0fd84a07e45a54d9424c6965a0ffca2d656ad8145d43fd"},"exact_current_manifest":{"git_blob":"3853121ac95cb98a3ac86d5300a0cd61964cf0ee","bytes":207399,"sha256":"3da28e003178e99cc41f9762ff0ebae78424e2fb7f7eb4989804b11aae245b1b"},"entry":{"git_blob":"da9d909c24f1f0d008dc85b17d9c64df83119463","bytes":298,"sha256":"532a903e96716e30d24f4a40474a0671610bd8a5721d4862f10d08fe0ae612c2"},"origin":{"run_id":53264600442,"job_id":164951079706,"head":"700d61de68f679870146531badd9d364312bbca0","attempt":1,"run_number":1},"final_predicate_sites":317,"final_require_evaluations":2470},"actual_syntax_preflight":{"qualification":{"git_blob":"87f12c4b1bdc6dbd2d0b8b51419d5c023f4c7564","bytes":3824,"sha256":"6ba3cb6acc5cc57dd0d7091fc0dcca8ec6b0da942b95b24700e535c0cad80033"},"result":{"git_blob":"dc6d2b5df529bbcae61f3848a2f4388caa4f52ac","bytes":6482,"sha256":"0d8f104f69e6997b91895525d763727fd1cfd5e367d61bd23fd360d756b34ea3"},"receipt":{"git_blob":"f80a1aa9b1af847b1c04ce46932e455ae86a8541","bytes":1166,"sha256":"968ae284b1c221183ef8a59fca9ba87d4144967eaa34c9507e403211e3b3b431"},"comparisons":38,"subject_module_executions":0,"Lean_invocations":0,"not_the_current_native_origin":true},"observer_static_review":{"checker":{"git_blob":"cf2a973d9a87e842366cbc082c2ab6e4361c9920","bytes":24175,"sha256":"f16a48327fb3c62d1bda4590b6aae172d45810b971f799afe9c3b01f83e8d088"},"inputs":{"git_blob":"c01ec5a07bf46119905a33c67241dc45ec821fc8","bytes":10289,"sha256":"dd5e6d401079390e42d202cb70130ecdb3cf6e044e38660c93b1888bf6e133c9"},"checks":{"git_blob":"ab686fe5bf82cf99d21337c689677f1844766702","bytes":79709,"sha256":"0f95fe5e6cf5a726478509cd24796fc8220730dc6ea6846a250c4f555bac9dd2"},"comparisons":806,"exact_reproduction":true},"current_native38_publication_history":{"status":"ACTUAL_ROOT_PUBLICATION_COMPLETE_ORIGINAL_RUN_TERMINAL","publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"1b7808397ea88cdee3eae00ebb3b3a6b3520fd7e","bytes":874,"sha256":"13682989526bf8a8e9125075d6df7f8ff008c15fab7ff48f8dfab0a50d0d8475"},"publisher_entry":{"git_blob":"daf661c45bd411c5ca3d3ec0864b13ac26bc7a02","bytes":1112,"sha256":"e531db5056379a392cfc25df9aebb2ed690f01eee69b21d3af667eace79d48c3"},"publication_result":{"git_blob":"2f819df3691cbbee52d9f3fb7f50a0beffe1edf2","bytes":349,"sha256":"d45952aa1649ac9e78285ca84fe4bb9765e1a0539321853a824593e2c43176e0"},"initial_stage_checkpoint":"0cbef239c02adc97514cf8df9af3b3e014baa50b","initial_stage_readback":{"git_blob":"74c96b6a4ea2fefd808fef64099fcaa8506bbbe4","bytes":8603,"sha256":"8626dcbf09e2788b8714db099e48a3e0a2bb3c877f2d80c02b0c2454d02739c4"},"actual_activation_parent":"0cbef239c02adc97514cf8df9af3b3e014baa50b","actual_activation_head":"6a0a014ce25c0f13b89bcfec6028ac997f1277c1","automatic_retry":false,"qualification":"Exact Root publication entry, separate result pin and receipt authenticate the current Native38 origin. The completed data-only gate is separate. Current source/type dispositions and admission remain subject to whole authenticated original evidence."},"prior_native37_ratification":{"git_blob":"69b346ba5c663901e5eb73da2717a3b9cc0562a0","bytes":27473,"sha256":"ae0559c1878de013ac30c7ba790478bdcfb161e2763a9016a1b2674f50e50086"},"prior_native37_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"valid_results":1,"original_job_log_requests":1},"prior_native37_data_adopter_history":{"entry":{"git_blob":"f3cdaaec5224527285241db9bf9867ff66e639cd","bytes":1731,"sha256":"95cad8b2e55e562f1ba28160ae715c2a45d154dbdadbe4a40a8016fd767cce41"},"result":{"git_blob":"ea6543459b6c7ccfc5d13ba7ffed652acd358bb0","bytes":2586748,"sha256":"fe1661ca7d7c3e0c738c0e8a6741e3bbd6af7fe74336c1cb7be944a2f7fdf716"},"receipt":{"git_blob":"351fa2d4952139aba57cffbc33b717f2a3bb4695","bytes":2483,"sha256":"cb950afe99fbcbb6d19342444c29091f5779f9ec0c7f344b1112fd02b998275e"},"Root_peer":{"git_blob":"4f3293f5ca707328684e5b5b745ea14ba68d8734","bytes":2002,"sha256":"e74a06d377e17bf773ba848bbc07f12ba4a85f6edc6896f7270f13421e8678be"},"actual_invocations":1,"complete_results":1,"distinct_results":1},"prior_native37_publication_history":{"status":"ACTUAL_ROOT_PUBLICATION_COMPLETE_ORIGINAL_RUN_TERMINAL","publisher_invocations":1,"actual_native_activations":1,"activation_receipt":{"git_blob":"431791a53663750e9e1a0752cfa44644fce2e0b9","bytes":874,"sha256":"79ad8006f1ce7d061b4877c6f515bcce8935bbdafbbb406a7b6b0059858d8f2a"},"publisher_entry":{"git_blob":"082de52bf14f19bcb88eb4624f0d44b4c4161aec","bytes":1958,"sha256":"483feaad6e4394cb721db58020970efd0291cd5e1f79cbb05ad791f49e098603"},"publication_result":{"git_blob":"9017f1e28d1fc814edf47cedfedece010a7c8965","bytes":349,"sha256":"a8409b9afd5b6585247a80cd395c2ce4a5d0c3b909678a84a36f7cefa534857c"},"initial_stage_checkpoint":"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed","initial_stage_readback":{"git_blob":"a0fa8ba09d4460fbeb326127471e4bcb5840fac1","bytes":17740,"sha256":"7fd5c069a0f6099c5043ec06e60c7a98778cfaee91d53ceb9984218b3e7d3c56"},"actual_activation_parent":"1333d8a27d0f2ea5b106a9a5bbb5b785e348c9ed","actual_activation_head":"6eb629de7f4bba90658a8d8b06033bddc0bcf978","automatic_retry":false,"qualification":"Exact Root publication entry and separate result pin authenticate the single actual Native37 origin. The completed data-only gate remains separate, with zero source/type/provider/runtime execution. Original terminal outcome is mixed; no admission is inferred before complete byte observation and Root adoption."},"historical_native37_source":{"git_blob":"14f1089bcdc41b700646ca0fc6b88eee919c4283","bytes":251730,"sha256":"986413a1c9835775be7fa6aa6f3faa6220353fd553aed4716881873a0cf8d857"},"historical_native37_bindings":{"git_blob":"a770e1c80a1c6e7e81ede46e751f78030df859c1","bytes":96691,"sha256":"a9b1b4d742f4774812a85d7c8be4fceb809abb6c0f17ce7372ac472b4e8f8c26"},"historical_native37_input_map":{"git_blob":"246c639a73b90e637f56dbbc86886e029613b1f0","bytes":7362,"sha256":"a4628536fa87dc3a18fb5ad2d5b3b031edb94e5721dc1cedf33c24a04fbbad48"},"historical_native37_input_readback":{"git_blob":"cbc9b3cdd0cfd496be16ab87ebbdc7fb1510e076","bytes":2051,"sha256":"83d02ec81b2350c75c3e975a67a29099f1731d8919379f2be77f5a1f45ff58eb"},"historical_native37_receipt":{"git_blob":"351fa2d4952139aba57cffbc33b717f2a3bb4695","bytes":2483,"sha256":"cb950afe99fbcbb6d19342444c29091f5779f9ec0c7f344b1112fd02b998275e"},"historical_native37_result":{"git_blob":"ea6543459b6c7ccfc5d13ba7ffed652acd358bb0","bytes":2586748,"sha256":"fe1661ca7d7c3e0c738c0e8a6741e3bbd6af7fe74336c1cb7be944a2f7fdf716"},"historical_native37_entry":{"git_blob":"f3cdaaec5224527285241db9bf9867ff66e639cd","bytes":1731,"sha256":"95cad8b2e55e562f1ba28160ae715c2a45d154dbdadbe4a40a8016fd767cce41"},"historical_native37_peer":{"git_blob":"4f3293f5ca707328684e5b5b745ea14ba68d8734","bytes":2002,"sha256":"e74a06d377e17bf773ba848bbc07f12ba4a85f6edc6896f7270f13421e8678be"},"historical_native37_input":{"git_blob":"dd39edea277352865eaf3234fb80898a8d8f1816","bytes":10157989,"sha256":"dbc1e38c7a3e4edc29238fad2d9eb8088755b9c32cbb3952717b38b513612375"},"historical_native37_documents":{"plan":{"git_blob":"1f6931afcef999259673b22c86cabd352825a3d0","bytes":545016,"sha256":"bcb2ad5b18ed5592b518e2605e75ea6998d04a287e529bda0644866134975261"},"prior_providers":{"git_blob":"c440817a18a48edc104b80ad1e46a1a5bb7876d4","bytes":922424,"sha256":"9aad97fea4351e0486f71b8b851e161a8fb1886bfab8d0cb74610954db7d7726"},"prior_consumption":{"git_blob":"8d49f36a94befa61ec1b9ee963a1f650aff904fb","bytes":57393,"sha256":"123080fdab87d26fde888e0cb2f1ffe9bbd32c546f2e61cc936376ead706ee8b"},"prior_adoption":{"git_blob":"8165ae6057d58b97b9396f20ee3917bb332d1dcc","bytes":106731,"sha256":"b9e779448ed44ba629f2a54e85ac6828eba22bf1a7505d6167086f75f4b275ca"},"observation":{"git_blob":"115ad2b0925d1317d6d5f0ae269dbecac9a62c7b","bytes":108968,"sha256":"d453da7733e01542272137ccd5b75ecab8e650c2d7c219ad86efd7eae569b64e"},"observer_input":{"git_blob":"b5bd077ec9e3685b7f004e9d27f52ece7bdd63c8","bytes":48358,"sha256":"ffc11a6210740dbef49049e7a77007a3e483e2d07e49815ffd96c4c660a0eb17"},"member_readback":{"git_blob":"aa80013adcc74b2140504e54adb122fa94eff8dd","bytes":4448,"sha256":"ac2182b3d14d89964c2c0d89ba7b498ffc2b54e42790ea3b7c7be2ec1b4c56b4"},"initial_member_readback":{"git_blob":"e2423e09166233b31430dc0a6ffc0635b906930f","bytes":25235,"sha256":"4e0b908ce4ce9302be86fb33d16cc1cbbb6067329cf39ef087bd7a379d2c96a0"},"physical_stage_readback":{"git_blob":"31e2f651994822cfeb0edc28dee921ff550007af","bytes":37842,"sha256":"c34a6cdc4d4f80427482ca35b26daf5e1676f0cb885c412b88ff35e6c1d44a13"},"companion_stage_readback":{"git_blob":"9f9b68bb15d1c893ef1dc8fe3b816eb3e825df7f","bytes":6100,"sha256":"117f527f0e09318d07a6e875f5834d3e80030ef178b7c8d50ec3406420abe012"},"observer_receipt":{"git_blob":"24e3330285000a80b1a40792d8933e521ca8845f","bytes":1328,"sha256":"ebda7b797ea81e84f9039681c49bc41880f3040833fcda46ad6f017a6a999ffb"},"observer_entry":{"git_blob":"19bddbb3424cb082c0620301e118c8a2acab5306","bytes":1773,"sha256":"fb163b9febd2654ba66150ed8740d6766bb16ed97e131f3331ae4c79c05a0e35"},"observer_peer":{"git_blob":"7381b1eb0b10a161f9cbb78e190f9e1293b6c89d","bytes":2123,"sha256":"d4d4f3193b547d6590522a8bd00d77609b75d2bacfd46b1999c9234d1272ee00"},"original_log_receipt":{"git_blob":"7c44a80d41ad6c6f11d18cfa8e51b83cb6e97607","bytes":885,"sha256":"d2314bb1f2add8fa7be7c1da46179da7031dd9ac308b6857c7c1f9231e4624f8"},"original_log_entry":{"git_blob":"86d7a0e30b57a48fc9f697a6204984554be5dc73","bytes":404,"sha256":"f1b675c44f26ee760762a053fcf113afd096e4511c456b01b6d81441dda1bb99"},"raw_tree_metadata":{"git_blob":"be3d15a46e71a3e8281a9d6714bce6c8edb624e4","bytes":27344,"sha256":"bd0830ca1002b7af6554dd53a5c895ea6648eb6604a511d13bb46ec581b4f5e4"},"prior_ratification":{"git_blob":"f2335638e6efdea803cab5cdc39f8da62b1a8e40","bytes":24306,"sha256":"5c2ffc639f418692bb8504ed77d9b82f14a322dc83a526d6fd79597b4813a99d"},"historical_native34_input":{"git_blob":"2ee00e5300135040b2f7e857eebf4f8a83f4ae94","bytes":4086092,"sha256":"ca8008c83d8919b506ec3770fec60d5c88929244d2efc000eec1838976e880c5"},"prior_adopter_receipt":{"git_blob":"a83c4d29f26b72781e37697b39f4a6bd774fb3de","bytes":2044,"sha256":"c423dead7da41d8b2f0ed3a0a2ec57e44004aca654a5c12df90080f236d9144b"},"prior_adopter_entry":{"git_blob":"31eb648892d48e23111a5747ca747c3cbe8ea97e","bytes":1486,"sha256":"835b0f2d94cafc3151195a7e2f4936e94125288effce9ab9f86e814120015eae"},"prior_adopter_result":{"git_blob":"1bde0f1e2b545fd26981f99394c5350dac6fc4bf","bytes":2424651,"sha256":"4d4f9290370270800ca584c2befb081d2301ab3ba49a5850183c12bfe5db77dc"},"zero35":{"git_blob":"773964ada8cb1d8f6d737b7d52c807f2ef30ab50","bytes":11155,"sha256":"143372c6e564480d08a90fcc3f468e1cc085a646bddc417862e21fb95a845fcb"},"zero36":{"git_blob":"2c45c2371ca4edc636744b5061ccd5b1e0d7cba4","bytes":12697,"sha256":"d6860e339a326f2c2f7d2a0abb26097fb6602b2f36cfeaa1c6be200eae830d90"},"complete_validation_receipt":{"git_blob":"94643af7806fcdd6fc34b3e714891f7baf90ec9a","bytes":4052,"sha256":"201ad1e99b9e2a1bf5b5a9899c166944f8203755ca259d739e5b8fefdacce0aa"},"complete_validation_result":{"git_blob":"2838766360ad1ede180db236a68a1b2017bb4d58","bytes":672655,"sha256":"a22476a906c7b72310328a84da5f9d80205661efc9076da296bebab4f983e8d8"},"current_publication_receipt":{"git_blob":"431791a53663750e9e1a0752cfa44644fce2e0b9","bytes":874,"sha256":"79ad8006f1ce7d061b4877c6f515bcce8935bbdafbbb406a7b6b0059858d8f2a"},"current_publication_entry":{"git_blob":"082de52bf14f19bcb88eb4624f0d44b4c4161aec","bytes":1958,"sha256":"483feaad6e4394cb721db58020970efd0291cd5e1f79cbb05ad791f49e098603"},"current_publication_result":{"git_blob":"9017f1e28d1fc814edf47cedfedece010a7c8965","bytes":349,"sha256":"a8409b9afd5b6585247a80cd395c2ce4a5d0c3b909678a84a36f7cefa534857c"},"current_publisher_source":{"git_blob":"a85abd2904e292e1912f298aa5c6584193e811a1","bytes":5163,"sha256":"581fba6eb4d4aafac5d6f36d87e745b84039379c2e6d6359e9844f4eb977eb3a"},"current_release":{"git_blob":"adf04dcda42b80a4cd5812f3fe01f42b330e0cd3","bytes":2817,"sha256":"abf05c862ddadb87484a3a5fabceda80793fb331d5bffa51b195e7e613e298b8"},"current_control_peer":{"git_blob":"9a8d920ffcbfdf470132fe40fc15d19a39e5fd68","bytes":4719,"sha256":"7155e02a0545ccc071c04494fb2301c92b940a5588b1634e40f907004daba583"},"current_initial_stage_readback":{"git_blob":"a0fa8ba09d4460fbeb326127471e4bcb5840fac1","bytes":17740,"sha256":"7fd5c069a0f6099c5043ec06e60c7a98778cfaee91d53ceb9984218b3e7d3c56"},"prior_observer_error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"}},"actual_gate_receipt_record":{"schema":"P196_NATIVE38_CUSTODY_VALIDATION_ACTUAL_RECEIPT_V1","status":"COMPLETE_EXACT_DATA_VALIDATION_PASSED_CLOSED","origin":{"run_id":53264600442,"job_id":164951079706,"head":"700d61de68f679870146531badd9d364312bbca0","attempt":1,"run_number":1},"entry":{"git_blob":"da9d909c24f1f0d008dc85b17d9c64df83119463","bytes":298,"sha256":"532a903e96716e30d24f4a40474a0671610bd8a5721d4862f10d08fe0ae612c2"},"original_log":{"git_blob":"77e01ad87bc95cd6468fc8c0b7231f6786fd997a","bytes":13547,"sha256":"1559c4434b3cb31eea849a652265c3eb613af00c48bd05347a22c7946405d7eb"},"envelope":{"git_blob":"28be2f2f145cecbedee0217ebadef6dae96d11a2","bytes":1588,"sha256":"c6ef6ced7bace03f88725c8046493f2075cda44d3a554014095123591f93224b"},"result":{"git_blob":"09d2a33b8adc11eec4f326624828087ebeae6dc2","bytes":364130,"sha256":"6b1da39d396cb956f54835584634e5bf1297a8950945398a9768339374ff2870"},"input":{"git_blob":"86a48d8e508822a54a37ccdf46a375184d394393","bytes":102648,"sha256":"cf66269328927b00750018eab2305cc39e9894b41b68159e5376dd984ea669e6"},"checker":{"git_blob":"7f95d310cd158f7b22ca43396bb70e9f56bef589","bytes":22305,"sha256":"1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"},"controller":{"git_blob":"aaa13a5c341e06f18dccea4ea6a696ebca93dd35","bytes":724292,"sha256":"c54ef78a30b9e8acee0fd84a07e45a54d9424c6965a0ffca2d656ad8145d43fd"},"manifest":{"git_blob":"3853121ac95cb98a3ac86d5300a0cd61964cf0ee","bytes":207399,"sha256":"3da28e003178e99cc41f9762ff0ebae78424e2fb7f7eb4989804b11aae245b1b"},"whole_documents":334,"document_bytes":38285113,"require_evaluations":2470,"predicate_sites":317,"unvisited_sites":0,"findings":[],"execution":{"data_only_checker_invocations":1,"extracted_validate_inputs_invocations":1,"whole_controller_module_execution":0,"controller_main_invocations":0,"runtime_installs":0,"provider_restores":0,"source_compiler_invocations":0,"imported_type_compiler_invocations":0,"original_endpoint_requests":0,"observer_invocations":0,"adopter_invocations":0,"publisher_invocations":0},"original_job_log_requests":1,"prior_failed_gate":{"git_blob":"22e64f968baa20bdad52bee080a17a42f66fe664","bytes":3070,"sha256":"cd6bb5762e6f32f2e21a6dd0808ef1e0e53e7426ca0024e4a54905a3c355bfa0"},"qualification":"One real complete CPython data gate; source/type/native execution not performed by this gate."},"actual_failed_gate_receipt_record":{"schema":"P196_NATIVE38_FULL_VALIDATION_FAILURE_RECEIPT_V1","status":"MEASURED_DATA_GATE_FAILURE_NO_NATIVE_ENTRY","origin":{"run_id":53263330568,"job_id":164947101509,"head":"7c5ed42c86e33000d5fe5dcb005adbfaad32d142","attempt":1,"run_number":1},"original_log":{"git_blob":"0619407a96353cc6a2c5b4d04ed440b75531c62e","bytes":13776,"sha256":"d73773e4c5002e8db97be6444ba235b746455745292c31317554724296d12058"},"original_log_entry":{"git_blob":"ef08708456e9f29093d562402ab9a5a0ec8dc617","bytes":295,"sha256":"422a10028820b2f8c808e674aa25d1ed73d8b6ea13ceb2f9696745baed786cb9"},"result":{"git_blob":"42ac2c95ae7d314836b2a7990b1c8ee63cc59648","bytes":266338,"sha256":"60c1cc444e59f3968dea9bd91c8611bc1421bbf79f427a953c63e734045d9632"},"envelope":{"git_blob":"4e1b5c6a935153a8b6098b888597f1545b3cdeb5","bytes":1581,"sha256":"cc3e2e6023e76baf8a8abbc80a1243e958dd5b42cdad013ac9fea92cf3bd2c72"},"stdout":{"git_blob":"950cb9bf73cd2edca5987cd8716b24e7fc150bab","bytes":237,"sha256":"eb914be113ac27f186ddba2599e3f13f87d11b058c40587c6c68a575c14567df"},"controller":{"git_blob":"20cee8d808d3a73039186c174c96c1fb2bf161f1","bytes":723940,"sha256":"bace2270f69d494e80a4f02af876ccebdfe48f6faa434005a46d2d6638afaa2f"},"manifest":{"git_blob":"8cef19815d343f32dbdf4303d9a82b7bafca6414","bytes":207399,"sha256":"bcd5af4b686e052a81c1fee2a28b4216692572359a304afca95eecddfbbdd355"},"complete_document_count":334,"complete_document_bytes":38282540,"require_evaluations_before_failure":2008,"unvisited_predicate_sites":23,"measured_failure":{"controller_line":4344,"expression":"custody37['documents'] == observation37['documents']","custody_keys":["run","jobs","result","inventory","activation"],"observer_keys":["run","jobs","result","inventory","activation","custody"],"all_five_common_pins_equal":true,"additional_observer_custody_pin":{"git_blob":"e0d8c489ae9cf1a86a953cc5ec178f58a7ec187c","bytes":3607,"sha256":"6e6ac4d7247711559ce3919d7322e886bc7a676156aab88be95cbd100103b67a"},"expected_custody_pin":{"git_blob":"e0d8c489ae9cf1a86a953cc5ec178f58a7ec187c","bytes":3607,"sha256":"6e6ac4d7247711559ce3919d7322e886bc7a676156aab88be95cbd100103b67a"},"error":"Exact current custody selectors bind original bytes and sole original log"},"execution":{"data_gate_invocations":1,"source_compiler":0,"type_compiler":0,"provider_restore":0,"runtime_install":0},"disposition":"Original data gate closed; repair exact selector and independently validate new data-gate route before native38. Mathematical subjects remain unentered and unchanged.","mathematical_status":"Original196 and unrestricted all-N DFA remain open."}};
function verifyRetainedNative38History(input){
  const B=NATIVE38_ADOPTION_BINDINGS;
  const require=(ok,label)=>{if(!ok)throw Error("Native38 adoption input: "+label);};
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
  require(input&&input.schema==="P196_FINITE196_NATIVE38_ADOPTION_BUILDER_INPUT_V1","exact input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete documents");
  const plan=read(D.plan,"plan",B.plan);
  const prior=read(D.prior_providers,"prior198",B.prior_providers);
  const ledger=read(D.prior_consumption,"prior1137",B.prior_consumption);
  const priorAdoption=read(D.prior_adoption,"prior Native37 complete adoption",B.prior_adoption);
  const obs=read(D.observation,"Root actual observation",B.actual_evidence.observation);
  const observedInput=read(D.observer_input,"Root actual observer input",B.actual_evidence.observer_input);
  const rawReadback=read(D.member_readback,"complete current-member readback",B.actual_evidence.member_readback);
  const initialReadback=read(D.initial_member_readback,"initial whole-text/tree readback",B.actual_evidence.initial_member_readback);
  const rb={...rawReadback,members:initialReadback.checks.map(r=>({path:r.path,pin:r.pin,matched:r.tree_match===true&&(r.text_readback===true||rawReadback.binary_checks.some(b=>b.path===r.path&&b.matched===true&&equal(b.expected,r.pin)&&equal(b.actual,r.pin)))})),file_count:rawReadback.total_members,physical_checkpoint:rawReadback.commit};
  const physicalReadback=read(D.physical_stage_readback,"physical original-member placement readback",B.actual_evidence.physical_stage_readback);
  const observerReceipt=read(D.observer_receipt,"Root actual observer receipt",B.actual_evidence.observer_receipt);
  const retainedMap=read(D.historical_native37_input_map,"exact immutable Native37 input map",B.historical_native37_input_map);
  exact([retainedMap.schema,retainedMap.input_schema,retainedMap.source,retainedMap.bindings],["P196_NATIVE37_ADOPTER_INPUT_MAP_V1","P196_FINITE196_NATIVE37_ADOPTION_BUILDER_INPUT_V1",B.historical_native37_source,B.historical_native37_bindings],"whole prior validation input interface");
  exact(retainedMap.documents,B.historical_native37_documents,"all33 exact historical input roles");
  require(input.retained_native37_documents&&typeof input.retained_native37_documents==="object","whole retained document hydration");
  exact(Object.keys(input.retained_native37_documents).sort(),Object.keys(retainedMap.documents).sort(),"no omitted or added historical input role");
  const retainedD={};
  for(const [name,pin] of Object.entries(retainedMap.documents)){
    const w=input.retained_native37_documents[name];require(w&&typeof w.raw==="string"&&pinOK(w.pin),"retained Native37 whole document "+name);exact(textPin(w.raw),w.pin,"retained Native37 whole-byte identity "+name);exact(w.pin,pin,"retained Native37 immutable authority "+name);retainedD[name]={raw:w.raw,pin:w.pin};
  }
  const retainedInput={schema:retainedMap.input_schema,documents:retainedD};
  const retained=verifyRetainedNative37History(retainedInput);
  const retained195=retained.prior,retained1130=retained.ledger;
  const ratification37=read(D.prior_ratification,"actual Native37 Root ratification",B.prior_native37_ratification);
  const receipt37=read(D.prior_adopter_receipt,"actual Native37 data-adopter receipt",B.historical_native37_receipt);
  const entry37=read(D.prior_adopter_entry,"actual Native37 data-adopter entry",B.historical_native37_entry);
  const result37=read(D.prior_adopter_result,"retained completed Native37 data result",B.historical_native37_result);
  const inputReadback37=read(D.prior_adopter_input_readback,"actual original input ranged readback",B.historical_native37_input_readback);
  exact([inputReadback37.schema,inputReadback37.status,inputReadback37.input,inputReadback37.whole_constituent_documents,inputReadback37.whole_constituent_document_bytes,inputReadback37.mismatches],["P196_NATIVE37_FULL_INPUT_RANGED_READBACK_V1","ALL_FULL_INPUT_LINES_MATCH",B.historical_native37_input,33,9170605,0],"original serialized input identity separately retained");
  require(Array.isArray(inputReadback37.ranges)&&inputReadback37.ranges.length>0&&inputReadback37.ranges.every(r=>r.matched===true&&r.sha===B.historical_native37_input.git_blob),"complete saved original input ranges");
  exact([ratification37.schema,ratification37.status],["P196_NATIVE37_ROOT_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS"],"actual198 ratification schema");
  exact(ratification37.actual_authority,{providers:B.prior_providers,current:B.prior_consumption,adoption:B.prior_adoption},"exact current198 authority");
  exact(ratification37.prior_authority,{providers:plan.baseline.actual195,current:plan.baseline.current1130,adoption:plan.baseline.native34_adoption,ratification:plan.baseline.native34_ratification},"all retained195 authority pins");
  exact(ratification37.counts,{prior_providers:195,admitted:3,providers:198,entered:7,rejected:4,uninvoked:2,unresolved:0,no_source_entry:0,exclusions:1137,new_public_types:13,new_ordered_audits:13,object_bytes:109550152},"actual Native37 complete mixed partition");
  exact(ratification37.execution,{publisher:1,native:1,source:7,imported_type:3,original_job_log:1,observer_invocations:1,observer_completions:1,valid_observations:1,data_adopter:1},"actual Native37 exact execution accounting");
  exact([ratification37.original196,ratification37.unrestricted_all_N_DFA],["OPEN","OPEN"],"no enlarged global claim");
  exact(ratification37.adopter,{source:B.historical_native37_source,Root_peer:B.historical_native37_peer,entry:B.historical_native37_entry,input:B.historical_native37_input,input_readback:B.historical_native37_input_readback,result:B.historical_native37_result,receipt:B.historical_native37_receipt},"actual37 exact adopter chain");
  exact(ratification37.observer,{source:NATIVE37_ADOPTION_BINDINGS.observer,plan:NATIVE37_ADOPTION_BINDINGS.plan,Root_peer:NATIVE37_ADOPTION_BINDINGS.observer_peer,entry:NATIVE37_ADOPTION_BINDINGS.actual_evidence.observer_entry,input:NATIVE37_ADOPTION_BINDINGS.actual_evidence.observer_input,result:NATIVE37_ADOPTION_BINDINGS.actual_evidence.observation,receipt:NATIVE37_ADOPTION_BINDINGS.actual_evidence.observer_receipt},"prior observer source/result roles");
  exact([priorAdoption.observer,priorAdoption.observer_plan,priorAdoption.observer_result,priorAdoption.observer_input,priorAdoption.observer_peer],[ratification37.observer.source,ratification37.observer.plan,ratification37.observer.result,retainedD.observer_input.pin,ratification37.observer.Root_peer],"retained observation subject/input/result");
  exact([receipt37.schema,receipt37.status],["P196_FINITE196_NATIVE37_ADOPTER_RECEIPT_V1","COMPLETED_EXACT_DATA_ADOPTION_RESULT"],"actual37 completed data adoption");
  exact(receipt37.execution,{data_adopter_invocations:1,completions:1,distinct_results:1,observer:0,native:0,source_type:0,provider:0,original_endpoints:0,refs:0},"actual37 data-only execution accounting");
  exact([receipt37.source,receipt37.input,receipt37.input_readback,receipt37.entry,receipt37.result,receipt37.Root_peer],[B.historical_native37_source,B.historical_native37_input,B.historical_native37_input_readback,B.historical_native37_entry,B.historical_native37_result,B.historical_native37_peer],"actual37 immutable invocation identities");
  exact(receipt37.outputs,{adoption:B.prior_adoption,current:B.prior_consumption,providers:B.prior_providers},"actual37 output pins");
  exact([entry37.schema,entry37.status,entry37.source,entry37.bindings,entry37.input,entry37.input_map,entry37.input_readback,entry37.Root_peer],["P196_FINITE196_NATIVE37_ADOPTER_ENTRY_V1","ROOT_DATA_ADOPTER_ENTERING",B.historical_native37_source,B.historical_native37_bindings,B.historical_native37_input,B.historical_native37_input_map,B.historical_native37_input_readback,B.historical_native37_peer],"exact prior data entry");
  exact([entry37.expected_observation,entry37.invocations,entry37.mode,entry37.source_type_provider_observer_original_invocations],[NATIVE37_ADOPTION_BINDINGS.actual_evidence.observation,1,"SYNCHRONOUS_DATA_ONLY",0],"prior actual observation and data boundary");
  exact([result37.schema,result37.status],["P196_FINITE196_NATIVE37_ADOPTION_BUILDER_RESULT_V1","DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION"],"completed prior result schema");
  exact(read(result37.documents.providers,"saved actual198 output",B.prior_providers),prior,"whole actual198 result retained");
  exact(read(result37.documents.current,"saved current1137 output",B.prior_consumption),ledger,"whole current1137 result retained");
  exact(read(result37.documents.adoption,"saved adoption37 output",B.prior_adoption),priorAdoption,"whole adoption37 result retained");
  exact(prior.providers.slice(0,195),retained195.providers,"all first195 complete rows literal");
  exact(prior.providers.slice(195),priorAdoption.source_and_type_admissions,"only exact three actual37 rows appended");
  exact(priorAdoption.source_and_type_admissions,retained.admissions,"prior generic source/type/axiom gates retained");
  exact(priorAdoption.source_and_type_admissions,ratification37.admitted,"Root exact admitted rows");
  exact([priorAdoption.rejected_sources,priorAdoption.uninvoked],[ratification37.rejected,ratification37.uninvoked],"Root exact rejected/uninvoked rows");
  exact([priorAdoption.consumed,priorAdoption.uninvoked,priorAdoption.rejected_sources,priorAdoption.unresolved_sources,priorAdoption.no_source_entry],[retained.consumed,retained.uninvoked,retained.rejected,retained.unresolved,retained.notEntered],"entire retained generic partition");
  exact(ledger.excluded_source_ids,[...new Set([...retained1130.excluded_source_ids,...priorAdoption.consumed.map(r=>r.source.git_blob)])].sort(),"actual1137 exact consumed union");
  exact(prior.binary_full_readback,{prior195:retained195.binary_full_readback,native37:priorAdoption.binary_full_readback},"literal outer prior195/native37 custody");
  for(const key of Object.keys(NATIVE37_ADOPTION_BINDINGS).filter(k=>k.startsWith("prior_native")&&Object.prototype.hasOwnProperty.call(priorAdoption,k)))exact(priorAdoption[key],NATIVE37_ADOPTION_BINDINGS[key],"retained historical field "+key);
  exact([plan.prior_actual_authority.adoption,plan.prior_actual_authority.ratification],[B.prior_adoption,B.prior_native37_ratification],"plan immediate prior authority");
  exact([plan.prior_actual_authority.native37_observer_execution,plan.prior_actual_authority.native37_data_adopter_history,plan.prior_actual_authority.native37_publication_history],[B.prior_native37_observer_execution,B.prior_native37_data_adopter_history,B.prior_native37_publication_history],"whole prior37 observer/adopter/publication histories");
  exact(priorAdoption.current_native37_publication_history,B.prior_native37_publication_history,"literal prior37 publication history");
  for(const n of [35,36]){
    const history=B["prior_native"+n+"_zero_entry_history"],zero=read(D["zero"+n],"closed Native"+n+" zero-entry history",history.closure);
    exact(plan.prior_actual_authority["native"+n+"_zero_entry_history"],history,"whole retained zero-entry history "+n);
    exact(priorAdoption["prior_native"+n+"_zero_entry_history"],history,"prior adopted zero-entry history "+n);
    exact([history.new_adoption_created,history.observer_invoked,history.adopter_invoked],[false,false,false],"no invented zero-entry adoption "+n);
    exact(zero,JSON.parse(retainedD["zero"+n].raw),"entire zero-entry cause and original195 authority unchanged "+n);
  }
  exact(plan.complete_validation_preflight,B.actual_complete_validation_preflight,"separate actual complete-Python preflight");
  exact(plan.syntax_only_preflight,B.actual_syntax_preflight,"separate actual syntax preflight");
  const gateReceipt=read(D.complete_validation_receipt,"closed successful complete validation receipt",B.actual_complete_validation_preflight.receipt);
  const gateResult=read(D.complete_validation_result,"whole actual complete validation result",B.actual_complete_validation_preflight.result);
  const failedGateReceipt=read(D.failed_validation_receipt,"separate closed failed data-gate receipt",B.actual_complete_validation_preflight.previous_closed_failed_attempt.receipt);
  exact(gateReceipt,B.actual_gate_receipt_record,"whole successful data-gate receipt");
  exact(failedGateReceipt,B.actual_failed_gate_receipt_record,"whole distinct failed data-gate receipt");
  exact([gateReceipt.schema,gateReceipt.status,gateReceipt.findings],["P196_NATIVE38_CUSTODY_VALIDATION_ACTUAL_RECEIPT_V1","COMPLETE_EXACT_DATA_VALIDATION_PASSED_CLOSED",[]],"actual isolated gate closure");
  exact([gateReceipt.checker,gateReceipt.input,gateReceipt.result,gateReceipt.controller,gateReceipt.manifest],[B.actual_complete_validation_preflight.checker,B.actual_complete_validation_preflight.input,D.complete_validation_result.pin,plan.frozen.controller,plan.frozen.manifest],"exact gate input/result/current controls");
  exact([gateReceipt.execution.data_only_checker_invocations,gateReceipt.execution.extracted_validate_inputs_invocations,gateReceipt.original_job_log_requests],[1,1,1],"one successful fresh gate and sole gate log");
  for(const k of ["whole_controller_module_execution","controller_main_invocations","runtime_installs","provider_restores","source_compiler_invocations","imported_type_compiler_invocations","original_endpoint_requests","observer_invocations","adopter_invocations","publisher_invocations"])exact(gateReceipt.execution[k],0,"isolated gate no "+k);
  exact([gateResult.status,gateResult.input,gateResult.documents_whole_read,gateResult.document_bytes,gateResult.findings],["PASS_COMPLETE_PINNED_VALIDATION",B.actual_complete_validation_preflight.input,334,38285113,[]],"all preflight payloads verified");
  exact(gateResult.cases.map(r=>[r.name,r.actual_outcome,r.matches_expected,r.require_evaluations,r.validate_inputs_predicate_sites.length,r.validate_inputs_unvisited_require_sites.length]),[["fresh_native38_custody_repair_full_validation","RETURNED",true,2470,317,0]],"every current Python predicate reached and passed");
  exact([gateReceipt.require_evaluations,gateReceipt.predicate_sites,gateReceipt.unvisited_sites,gateReceipt.prior_failed_gate],[2470,317,0,B.actual_complete_validation_preflight.previous_closed_failed_attempt.receipt],"failed route retained without replay");
  exact(plan.counts,B.expected_counts,"frozen selected counts");
  exact(plan.historical_native11_pre_entry,B.historical_native11_pre_entry,"closed Native11 history only; no admission or consumption");
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy198 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"fixed original origin");
  exact([prior.schema,ledger.schema,priorAdoption.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption],"unchanged baseline schemas");
  exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[198,198,109550152],"actual198 baseline");
  exact(prior.adoption,B.prior_adoption,"baseline original adoption");
  exact(prior.current1137,B.prior_consumption,"baseline consumption authority");
  exact(plan.baseline.actual198,B.prior_providers,"plan baseline198");
  exact(plan.baseline.current1137,B.prior_consumption,"plan baseline1137");
  exact(plan.baseline.native37_adoption,B.prior_adoption,"plan current Native37 admission");
  exact(prior.retained_actual195,plan.baseline.actual195,"literal retained actual192 authority");
  exact(priorAdoption.prior_actual195,prior.retained_actual195,"prior adoption retained actual192");
  exact(plan.baseline.held_base_safety_adoption,B.prior_held_base_safety_adoption,"plan separate held BaseSafety admission");
  exact(priorAdoption.prior_held_base_safety_adoption,B.prior_held_base_safety_adoption,"prior Native24 retained held admission");
  exact(plan.baseline.native12_adoption,B.prior_native12_adoption,"plan retained Native12 authority");
  exact(priorAdoption.prior_native12_adoption,B.prior_native12_adoption,"prior Native24 retained Native12 authority");
  exact(plan.held_base_safety_actual_authority.adoption,B.prior_held_base_safety_adoption,"exact separately qualified source and corrected-type origin");
  exact(plan.held_base_safety_actual_authority.source_consumption_delta,0,"held qualification consumes no additional source");
  require(Array.isArray(ledger.excluded_source_ids)&&ledger.count===1137&&ledger.excluded_source_ids.length===1137&&new Set(ledger.excluded_source_ids).size===1137,"exact unique prior consumption");
  require(Array.isArray(prior.providers)&&new Set(prior.providers.map(r=>r.module)).size===198,"unique prior modules");
  exact(prior.providers.reduce((n,r)=>n+r.object.bytes,0),109550152,"prior object total");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact observed input schema");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){
    const d=observedInput.documents[name];native[name]=read(d,"native "+name);refs[name]=d.pin;
  }
  exact(obs.schema,"P196_FINITE196_NATIVE38_OBSERVATION_V1","observation schema");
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
  exact([custody.schema,custody.status,custody.run_id,custody.job_id,custody.head],["P196_FINITE196_NATIVE38_ROOT_CUSTODY_V1","ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE",B.origin.run_id,B.origin.job_id,B.origin.head],"Root current custody");
  for(const name of ["run","jobs","result","inventory","activation"])exact(custody.documents[name],refs[name],"Root authenticated "+name);
  exact(Object.keys(custody.documents).sort(),["activation","inventory","jobs","result","run"],"exact five-key Root custody map");
  exact(Object.keys(obs.documents).sort(),["activation","custody","inventory","jobs","result","run"],"exact six-key observer map");
  exact(obs.documents.custody,refs.custody,"separate exact custody-record identity");
  require(custody.complete_current_member_access===true&&pinOK(custody.original_job_log),"complete Root byte custody");
  exact(native.result.inventory,refs.inventory,"result inventory pointer");
  exact([native.result.run_id,native.result.head],[B.origin.run_id,B.origin.head],"result origin");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE38_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"original inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"full current inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"observer read every current member");
  exact([rawReadback.schema,rawReadback.status,rawReadback.inventory],["P196_NATIVE38_COMPLETE_ORIGINAL_MEMBER_READBACK_V1","ALL_121_ORIGINAL_MEMBERS_WHOLE_BYTE_VERIFIED",refs.inventory],"exact complete current-byte readback");
  exact([rawReadback.origin,initialReadback.origin],[B.origin,B.origin],"both whole-read stages exact origin");
  exact([initialReadback.schema,initialReadback.inventory,initialReadback.raw_tree],["P196_NATIVE38_INITIAL_ORIGINAL_MEMBER_READBACK_V1",refs.inventory,inv.raw_tree],"initial whole-text/tree record");
  exact(rawReadback.text_readback,D.initial_member_readback.pin,"complete record exact initial text record");
  exact([rawReadback.total_members,rawReadback.total_bytes,rawReadback.whole_text_members,rawReadback.whole_binary_members],[inv.file_count,inv.total_bytes,109,12],"complete121 text/binary totals");
  exact([initialReadback.whole_text_members,initialReadback.binary_members_pending_physical_base64_read],[109,0],"published initial record has zero pending binary reads; all12 complete reads checked separately");
  require(initialReadback.checks.length===inv.files.length&&new Set(initialReadback.checks.map(r=>r.path)).size===inv.files.length,"one initial record per current member");
  require(rawReadback.binary_checks.length===12&&new Set(rawReadback.binary_checks.map(r=>r.path)).size===12,"twelve distinct complete binary reads");
  const binaryMembers=inv.files.filter(row=>row.path.endsWith(".olean"));
  exact(rawReadback.binary_checks.map(r=>r.path).sort(),binaryMembers.map(r=>r.path).sort(),"all and only actual binary members read");
  for(const row of initialReadback.checks){
    exact(row.tree_match,true,"initial exact tree identity "+row.path);
    if(row.path.endsWith(".olean")){
      exact(row.text_readback,null,"initial binary not mislabeled as text "+row.path);
      const binary=rawReadback.binary_checks.find(r=>r.path===row.path);
      require(binary&&binary.matched===true,"complete binary verified "+row.path);
      exact([binary.expected,binary.actual],[row.pin,row.pin],"whole binary expected/actual "+row.path);
    }else exact(row.text_readback,true,"whole UTF8 text verified "+row.path);
  }
  exact([rawReadback.source_compiler_invocations_by_reader,rawReadback.type_compiler_invocations_by_reader,rawReadback.original_log_retrievals_by_reader],[0,0,0],"readback causes no proof/log replay");
  exact([custody.complete_member_readback,custody.physical_path_readback],[D.member_readback.pin,D.physical_stage_readback.pin],"Root authenticates exact readback records");
  exact(custody.documents.inventory,rawReadback.inventory,"exact inventory custody");
  exact([rawReadback.commit,custody.physical_checkpoint,inv.raw_tree],[B.actual_evidence.physical_commit,B.actual_evidence.physical_commit,B.actual_evidence.raw_tree],"exact physical original identities");
  exact([rawReadback.checkpoint_readback,rawReadback.result,rawReadback.raw_tree],[D.physical_stage_readback.pin,refs.result,inv.raw_tree],"readback result/tree/physical links");
  const companionReadback=read(D.companion_stage_readback,"physical companion readback",B.actual_evidence.companion_stage_readback);
  const physicalPaths=new Map(),companionPaths=new Map();
  for(const [record,bound,paths,label] of [[physicalReadback,B.actual_physical_checkpoint,physicalPaths,"original"],[companionReadback,B.actual_companion_checkpoint,companionPaths,"companion"]]){
    exact([record.schema,record.status,record.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"whole "+label+" placement");
    exact([record.commit,record.tree,record.parent,record.paths],[bound.commit,bound.tree,bound.parent,bound.paths],"exact "+label+" checkpoint");
    require(Array.isArray(record.checks)&&record.checks.length===record.paths,"complete "+label+" cardinality");
    for(const row of record.checks){require(typeof row.path==="string"&&!paths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched "+label+" placement");paths.set(row.path,row.sha);}
  }
  const rawPrefix=plan.checkpoint_root+"/original/",metadataPrefix=plan.checkpoint_root+"/";
  exact([rawPrefix,metadataPrefix],[B.actual_member_prefix,B.actual_metadata_prefix],"exact physical prefixes");
  exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).sort(),inv.files.map(r=>rawPrefix+r.path).sort(),"exact physical121-member prefix");
  for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"physical original "+row.path);
  const rawTree=read(D.raw_tree_metadata,"complete original tree metadata",B.actual_evidence.raw_tree_metadata);
  exact([rawTree.sha,rawTree.truncated],[inv.raw_tree,false],"whole exact original tree");
  const rawTreeBlobs=rawTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0]));
  exact(rawTreeBlobs,inv.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole tree paths identities/sizes equal inventory");
  const originalCompanions={"RUN_FULL.json":refs.run,"JOBS.json":refs.jobs,"ORIGINAL_RESULT.json":refs.result,"ORIGINAL_INVENTORY.json":refs.inventory,"RAW_TREE.json":D.raw_tree_metadata.pin,"ORIGINAL_JOB.log":custody.original_job_log,"ORIGINAL_LOG_RECEIPT.json":D.original_log_receipt.pin,"LOG_ENTRY.json":D.original_log_entry.pin};
  for(const [name,pin] of Object.entries(originalCompanions)){
    require(pinOK(pin),"whole original companion "+name);
    const path=metadataPrefix+name,first=physicalPaths.get(path),second=companionPaths.get(path);
    require(first!==undefined||second!==undefined,"companion physically present "+name);
    if(first!==undefined)exact(first,pin.git_blob,"original-checkpoint companion "+name);
    if(second!==undefined)exact(second,pin.git_blob,"additive-checkpoint companion "+name);
  }
  const observationCompanions={"CUSTODY.json":refs.custody,"COMPLETE_MEMBER_READBACK.json":D.member_readback.pin,"observer-bound/ROOT_PEER.json":B.observer_peer,"observer-bound/ENTRY.json":D.observer_entry.pin,"observer-bound/OBSERVATION.json":D.observation.pin,"observer-bound/ACTUAL_RECEIPT.json":D.observer_receipt.pin,"observer-bound/Observer.mjs":B.observer,"observer-bound/Plan.json":B.plan,"observer-bound/Interface.json":B.observer_interface,"observer-bound/PreparedInput.json":D.observer_input.pin};
  for(const [name,pin] of Object.entries(observationCompanions))exact(companionPaths.get(metadataPrefix+name),pin.git_blob,"physical observer companion "+name);
  for(const row of rb.members){require(row.matched===true,"complete member match "+row.path);exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"whole-read physical placement "+row.path);}
  exact([custody.run_id,custody.job_id,custody.head,custody.stage,custody.attempt,custody.run_number],[B.origin.run_id,B.origin.job_id,B.origin.head,B.origin.stage,1,1],"whole readback exact original origin");
  exact([custody.result_record.pin,custody.result_record.result],[refs.result,native.result],"whole Root result-record custody");
  const logReceipt=read(D.original_log_receipt,"sole original log receipt",B.actual_evidence.original_log_receipt);
  const logEntry=read(D.original_log_entry,"sole original log entry",B.actual_evidence.original_log_entry);
  exact([logReceipt.schema,logReceipt.origin,logReceipt.complete_original_job_log_requests,logReceipt.original_result_marker_count],["P196_NATIVE38_ROOT_ORIGINAL_LOG_RECEIPT_V1",B.origin,1,1],"one original complete log receipt");
  exact([logReceipt.entry,logReceipt.log],[D.original_log_entry.pin,custody.original_job_log],"one actual log exact entry and full saved bytes");
  exact([logEntry.schema,logEntry.status,logEntry.run_id,logEntry.job_id,logEntry.head,logEntry.attempt,logEntry.original_job_log_requests,logEntry.automatic_retry],["P196_NATIVE38_ORIGINAL_LOG_ENTRY_V1","ENTERING_ONCE",B.origin.run_id,B.origin.job_id,B.origin.head,1,1,false],"sole log entry and no automatic retry");
  exact([logReceipt.source_type_provider_invocations_by_reader,custody.source_compiler_invocations_by_custody,custody.type_compiler_invocations_by_custody],[0,0,0],"custody no compiler replay");
  exact([logReceipt.complete_original_job_log_requests,custody.original_job_log_requests],[B.observer_execution.original_job_log_requests,1],"one original log distinct from immutable metadata reads");
  exact(observerReceipt.schema,"P196_ROOT_NATIVE38_OBSERVER_ACTUAL_RECEIPT_V1","actual observer receipt schema");
  exact([observerReceipt.status,observerReceipt.observation,observerReceipt.findings],["COMPLETED_ONCE",D.observation.pin,[]],"one completed exact valid result retained");
  exact([observerReceipt.source,observerReceipt.plan,observerReceipt.input,observerReceipt.peer],[B.observer,B.plan,D.observer_input.pin,B.observer_peer],"actual receipt exact source/plan/input/peer");
  exact(observerReceipt.origin,B.origin,"actual observer receipt origin");
  exact([observerReceipt.comparisons,observerReceipt.complete_batch,observerReceipt.current_members,observerReceipt.admitted_candidate_count,observerReceipt.admitted_full_types],[obs.comparisons,obs.complete_batch,inv.file_count,obs.admitted_source_count,obs.admitted_full_types],"receipt exact complete observation counts");
  exact([observerReceipt.observer_invocations,observerReceipt.source_type_provider_invocations,observerReceipt.old_original_endpoint_requests,observerReceipt.ref_mutations,observerReceipt.automatic_retry_allowed],[1,0,0,0,false],"one actual observer and no proof/endpoint/ref replay");
  exact([B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.valid_results,B.observer_execution.original_job_log_requests],[1,1,1,1],"current one complete valid observation separate from prior32");
  const observerEntry=read(D.observer_entry,"actual observer entry",B.actual_evidence.observer_entry);
  exact(observerReceipt.entry,D.observer_entry.pin,"receipt exact entry");
  exact([observerEntry.schema,observerEntry.status],["P196_ROOT_NATIVE38_OBSERVER_ENTRY_V1","ENTERING_EXACT_OBSERVER_ONCE"],"exact actual observer entry");
  exact([observerEntry.source,observerEntry.plan,observerEntry.input,observerEntry.peer,observerEntry.origin],[B.observer,B.plan,D.observer_input.pin,B.observer_peer,B.origin],"actual entry full source/plan/input/peer/origin");
  exact([observerEntry.whole_current_members,observerEntry.whole_current_bytes],[inv.file_count,inv.total_bytes],"entry whole current member custody");
  exact([observerEntry.old_original_endpoint_requests,observerEntry.source_type_provider_invocations,observerEntry.automatic_retry_allowed],[0,0,false],"observer entry pure boundary");
  const observerPeer=read(D.observer_peer,"distinct closed observer peer",B.observer_peer);
  exact([observerPeer.schema,observerPeer.status,observerPeer.findings],["P196_ROOT_NATIVE38_OBSERVER_DISTINCT_PEER_V1","CLOSED_EXACT_SOURCE_INPUT_REVIEW_PENDING_OBSERVATION",[]],"closed exact observer source/input peer");
  exact([observerPeer.source,observerPeer.plan,observerPeer.input,observerPeer.interface],[B.observer,B.plan,D.observer_input.pin,B.observer_interface],"peer exact source/plan/input/interface");
  exact(observerPeer.static,B.observer_static_review,"entire independently reproduced current observer static record");
  exact([observerPeer.static.comparisons,observerPeer.static.exact_reproduction],[806,true],"complete current observer static checks");
  exact(observerPeer.execution,{observer:0,native:0,source:0,type:0,provider:0,original_endpoints:0},"static peer performs no actual operation");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"observer no proof or old endpoint replay");
  exact(plan.current_publication_history,B.current_native38_publication_history,"whole current publication history");
  const publicationReceipt=read(D.current_publication_receipt,"original activation receipt",B.current_native38_publication_history.activation_receipt);
  exact([publicationReceipt.schema,publicationReceipt.publisher_invocations,publicationReceipt.publication_successful,publicationReceipt.findings],["P196_NATIVE38_ROOT_PUBLISHER_RECEIPT_V1",1,true,[]],"one successful original publication");
  const publicationEntry=read(D.current_publication_entry,"original publisher entry",B.current_native38_publication_history.publisher_entry);
  exact([publicationEntry.schema,publicationEntry.status],["P196_NATIVE38_ROOT_PUBLISHER_ENTRY_V1","ENTERING_REVIEWED_ACTIVATION_PUBLISHER"],"exact publisher entry");
  exact(publicationReceipt.entry,D.current_publication_entry.pin,"receipt binds publisher entry");
  exact(publicationEntry.publisher,B.control_publisher,"reviewed publisher identity");
  exact(B.current_native38_publication_history.automatic_retry,false,"no automatic retry in exact current publication history");
  exact([publicationEntry.peer,publicationEntry.release,publicationEntry.native_activation_calls],[plan.frozen.control_peer,plan.frozen.release,1],"entry exact release/peer and single activation");
  const publicationSuccess=read(D.current_publication_result,"separately saved publication result",B.current_native38_publication_history.publication_result);
  exact(publicationReceipt.result,D.current_publication_result.pin,"receipt exact complete external result pin");
  exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.ref.success,publicationSuccess.checks],[B.origin.stage,B.origin.head,refs.activation,true,6],"original activation with six successful parent checks");
  exact([publicationReceipt.head,publicationReceipt.actual_parent,publicationReceipt.activation],[B.origin.head,B.origin.stage,refs.activation],"receipt actual head/parent/activation");
  exact([publicationReceipt.source_type_calls_by_publisher,publicationReceipt.old_original_endpoint_requests],[0,0],"publisher no proof or old endpoint replay");
  exact([native.activation.controller,native.activation.manifest,native.activation.workflow,native.activation.peer,native.activation.release],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"activation exact frozen controls");
  exact([native.activation.source_count,native.activation.full_public_type_count,native.activation.ordered_audit_count,native.activation.prior_provider_compiler_invocations_authorized],[B.expected_counts.new_sources,B.expected_counts.public_types,B.expected_counts.ordered_audits,0],"fixed12/26 activation and no provider replay");
  exact([B.current_native38_publication_history.publisher_invocations,B.current_native38_publication_history.actual_native_activations],[1,1],"publisher1/native1");
  exact([B.current_native38_publication_history.actual_activation_parent,B.current_native38_publication_history.actual_activation_head],[B.origin.stage,B.origin.head],"actual parent/head history");
  exact([publicationEntry.stage,publicationEntry.stage_readback],[B.current_native38_publication_history.initial_stage_checkpoint,B.current_native38_publication_history.initial_stage_readback],"original physical publication stage");
  const expectedControlRows=["controller","manifest","workflow","peer","release"].map(name=>({name,path:name==="workflow"?plan.workflow_path:plan.checkpoint_root+"/"+({controller:"CONTROLLER.py",manifest:"MANIFEST.json",peer:"PEER.json",release:"ROOT_RELEASE.json"}[name]),pin:plan.frozen[name==="peer"?"control_peer":name]}));
  const publisherSource=D.current_publisher_source;
  require(publisherSource&&typeof publisherSource.raw==="string"&&pinOK(publisherSource.pin),"whole reviewed publisher source");
  exact(textPin(publisherSource.raw),publisherSource.pin,"publisher whole-byte identity");exact(publisherSource.pin,B.control_publisher,"exact reviewed publisher");
  for(const token of ['const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});','checks:checks.length','return{activation_absent:true};','throw Error("native38 actual-parent mismatch "+name)','force:false','release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"','Object.prototype.hasOwnProperty.call(release,k)'])require(publisherSource.raw.includes(token),"literal reviewed publisher guard "+token);
  const rootRelease=read(D.current_release,"whole flat Root release",plan.frozen.release);
  const rootPeer=read(D.current_control_peer,"whole Root control peer",plan.frozen.control_peer);
  const currentManifest=read(D.current_manifest,"complete exact current manifest",plan.frozen.manifest);
  exact([rootRelease.schema,rootRelease.status],["P196_FINITE196_NATIVE38_ROOT_RELEASE_V1","ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"],"exact flat release");
  for(const [name,pin] of Object.entries({controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,peer:plan.frozen.control_peer}))exact(rootRelease[name],pin,"literal flat release "+name);
  exact([rootPeer.schema,rootPeer.status,rootPeer.findings],["P196_COMPACT_FINITE196_NATIVE38_ROOT_CONTROL_PEER_V1","CLOSED_COMPACT_FINITE196_NATIVE38_CONTROL",[]],"distinct current control peer");
  exact(rootPeer.subject,{controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,publisher:B.control_publisher},"complete current control subject");
  exact([rootPeer.comparisons,rootPeer.root_reproduced_entire_ordered_static_result],[3384,true],"entire ordered author static check independently reproduced");
  exact(currentManifest.baseline,plan.baseline,"whole frozen manifest authority equals reviewed plan");
  exact([currentManifest.baseline.actual198,currentManifest.baseline.current1137,currentManifest.baseline.native37_adoption,currentManifest.baseline.native37_ratification],[B.prior_providers,B.prior_consumption,B.prior_adoption,B.prior_native37_ratification],"exact current198 authority");
  exact([rootRelease.counts,rootPeer.counts,currentManifest.counts,currentManifest.limits],[plan.counts,plan.counts,plan.counts,plan.limits],"frozen counts/runtime limits retained in actual manifest");
  exact([rootRelease.automatic_retry_allowed,rootRelease.accepted_provider_recompilation_allowed],[false,false],"release no retry or accepted-provider recompilation");
  for(const n of [35,36]){
    const z=currentManifest["native"+n+"_zero_entry_history"],h=B["prior_native"+n+"_zero_entry_history"];
    exact([z.closure,z.history],[h.closure,JSON.parse(D["zero"+n].raw)],"whole separately closed zero-entry evidence "+n);
    exact([z.new_adoption_created,z.normal_observer_invoked,z.old_original_route],[false,false,"CLOSED_NO_REENTRY"],"manifest zero-entry no fabricated observation/adoption "+n);
  }
  exact([rootRelease.actual_full_Python_gate,rootPeer.actual_full_Python_gate,publicationEntry.actual_data_gate],[B.actual_complete_validation_preflight.receipt,B.actual_complete_validation_preflight.receipt,B.actual_complete_validation_preflight.receipt],"actual data gate separate from source admission");
  const initialStageReadback=read(D.current_initial_stage_readback,"whole original control-stage readback",B.current_native38_publication_history.initial_stage_readback);
  exact([initialStageReadback.schema,initialStageReadback.status,initialStageReadback.commit,initialStageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.current_native38_publication_history.initial_stage_checkpoint,0],"original staged control custody");
  require(initialStageReadback.checks.length===initialStageReadback.paths&&initialStageReadback.checks.every(r=>r.matched===true),"all staged control paths match");
  for(const row of expectedControlRows)require(initialStageReadback.checks.some(x=>x.path===row.path&&x.sha===row.pin.git_blob&&x.matched===true),"exact canonical staged control "+row.name);
  exact([native.result.old_original_endpoint_requests,native.result.git_ref_changes],[0,0],"original result no prior endpoint or ref action");
  exact(native.activation.prior_provider_compiler_invocations_authorized,0,"activation no prior provider recompilation");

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
  if(consumed.length)exact(obs.restored_providers,198,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===198,"preentry restore scope");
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
  const totalProviders=198+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1137+consumed.length,"only actually consumed fresh identities added");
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
  const heldSourceStates=rejected.filter(s=>s.status==="SOURCE_PASS_TYPE_REJECTED"||s.status==="SOURCE_PASS_TYPE_TIMEOUT");
  const heldSourceObjects=heldSourceStates.map(s=>{
    const t=targets[s.index],folder="source_"+s.index,tf=folder+"_public_types";
    require(s.held_object&&pinOK(s.held_object)&&s.held_object.bytes>0,"positive held original source object "+s.index);
    exact(member(folder+"/"+t.module.split(".").at(-1)+".olean"),s.held_object,"whole held object exact original member "+s.index);
    exact(member(folder+"/SOURCE.lean.txt"),t.source,"literal held source "+s.index);
    exact(member(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"literal rejected type driver "+s.index);
    const qualified=read(D["held_qualified_"+s.index],"held non-adoptable original receipt "+s.index,member(folder+"/QUALIFIED_RECEIPT.json"));
    exact([qualified.index,qualified.module,qualified.source,qualified.original.status,qualified.original.candidate_object,qualified.usable_fresh_object],[s.index,t.module,t.source,"PASS",s.held_object,false],"held original source PASS remains outside qualification "+s.index);
    require(["REJECTED","TIMEOUT"].includes(qualified.imported_type_audit.status),"held imported type audit failed "+s.index);
    exact(qualified.status,"IMPORT_TYPE_AUDIT_"+qualified.imported_type_audit.status,"explicit held qualification failure "+s.index);
    exact(qualified.imported_type_audit.source,t.public_type_audit.source,"held type receipt original driver "+s.index);
    exact([qualified.imported_type_audit.original_subject_proof_recompilations,qualified.imported_type_audit.accepted_provider_source_invocations],[0,0],"no replay in held original type audit "+s.index);
    exact(qualified.original.printed_axioms.map(r=>r.declaration),t.audits,"complete held source audit order "+s.index);
    require(qualified.original.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"held source original standard axiom evidence "+s.index);
    require(!admissions.some(a=>a.index===s.index),"held source cannot enter provider list "+s.index);
    return{index:s.index,module:t.module,source:copy(t.source),object:copy(s.held_object),driver:copy(t.public_type_audit.source),required_public_types:t.public_type_audit.public_type_count,ordered_audits:copy(t.audits),source_receipt:member(folder+"/RECEIPT.json"),type_receipt:member(tf+"/RECEIPT.json"),qualified_receipt:member(folder+"/QUALIFIED_RECEIPT.json"),printed_source_axioms:copy(qualified.original.printed_axioms),original_run:copy(B.origin),disposition:copy(s),admitted:false,source_consumed:true,source_replay_authorized:false,qualification:"Original source PASS; imported type driver failure. Held outside provider authority; separate TYPE-ONLY qualification required."};
  });
  const sourceRejectedOnly=rejected.filter(s=>s.status==="SOURCE_REJECTED"||s.status==="SOURCE_TIMEOUT");
  exact({admitted:admissions.length,consumed:consumed.length,rejected:rejected.length,source_rejected:sourceRejectedOnly.length,held_source_objects:heldSourceObjects.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,public_types:admissions.reduce((n,r)=>n+r.public_types,0),ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),new_object_bytes:newBytes},B.actual_summary,"entire measured current observation partition without held-object admission");
  const origin=copy(B.origin);
  const retainedProviders=[...prior.providers,...admissions];
  exact(retainedProviders.slice(0,198),prior.providers,"first198 complete rows remain literal");
  require(new Set(retainedProviders.map(r=>r.module)).size===retainedProviders.length,"no qualified module replacement");
  exact(retainedProviders.reduce((n,r)=>n+r.object.bytes,0),109550152+newBytes,"derived total object bytes");
  return{status:"VALIDATED_RETAINED_NATIVE38_GATES_ONLY",prior,ledger,priorAdoption,obs,plan,admissions,consumed,uninvoked,rejected,unresolved,notEntered,states,selectedEvidence,heldSourceObjects,sourceRejectedOnly,newBytes,totalProviders,ids,origin,refs,native,rb,retainedProviders,retained};
}

/* Native39 exact actual evidence and concurrent held205 union. Root alone enters the data builder. */
const NATIVE39_ADOPTION_BINDINGS={
  "schema": "P196_NATIVE39_ADOPTION_BINDINGS_V1",
  "status": "ACTUAL_OBSERVATION_BOUND_PENDING_ROOT_DATA_ADOPTION",
  "plan": {
    "git_blob": "0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6",
    "bytes": 705842,
    "sha256": "18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef"
  },
  "observer": {
    "git_blob": "da5406d8d01667516999b6206360305a39d0705d",
    "bytes": 30536,
    "sha256": "433d636cbbbff78b4ff1b2f03dcd6d6fac7def924df8a3e0fad86e60db1c703e"
  },
  "observer_interface": {
    "git_blob": "ba1c38f60e55f95b577f5dd464cd3ac346eb5d32",
    "bytes": 5714,
    "sha256": "41a6cbc08abecb3c8872a5cd3d70eaddc920b05de6318b0476c517c8895fc37e"
  },
  "observer_peer": {
    "git_blob": "c7e5c002e92a328267a1ab187f24b053605f2ae2",
    "bytes": 2783,
    "sha256": "2bd8572742676303e7f5965ac12a2d43d088958f063a10b4a5675650c1ec8882"
  },
  "original_authority": {
    "providers": {
      "git_blob": "85805ef99f6c52c04b476dd08aebe3edbec3b36a",
      "bytes": 969994,
      "sha256": "52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b"
    },
    "current": {
      "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
      "bytes": 61108,
      "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
    },
    "adoption": {
      "git_blob": "40beae33185cf5555ee5dd74b31c00fd40a6952f",
      "bytes": 205090,
      "sha256": "f0ffbf97163b736dfe9a1099c9679912aa2995e68ce7221f1f1af96d0df87045"
    },
    "ratification": {
      "git_blob": "fc1a66577164b5c8c53653af342ec54fffa8b0a5",
      "bytes": 44537,
      "sha256": "2c21a79bda4236b339b7b13c03066bb4fcbffd0a59007966657d8b5bfbe4b6b4"
    }
  },
  "union_authority": {
    "providers": {
      "git_blob": "f32a4bcb3fe4a89da63acf9a2549e3c75b73025e",
      "bytes": 1006054,
      "sha256": "a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1"
    },
    "current": {
      "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
      "bytes": 61108,
      "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
    },
    "adoption": {
      "git_blob": "37c3df9a24fc0458a585657f88404e9e1859115b",
      "bytes": 166837,
      "sha256": "3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe"
    },
    "ratification": {
      "git_blob": "321e5ec02bb23b2536c6dfbe8f1d014714c1d727",
      "bytes": 2337,
      "sha256": "9fffac6d6e5f314f4a448e6a180fa4d063d4ee36b3db67057427bb0c3b881b4b"
    },
    "receipt": {
      "git_blob": "fb052d169b5765891a0f200b3810a2e3ee8c8b2c",
      "bytes": 1949,
      "sha256": "01388839db62b684b6392d72fbbcac75ae75499ab55e4b432675a53480b11a2e"
    },
    "result": {
      "git_blob": "5e0eb848b38544fd5e2799c90e97e59217acfc0f",
      "bytes": 1330762,
      "sha256": "62ccaf9259656a49d9564dadc9cc95b5da69712a182486a34cb263fae9d272de"
    },
    "entry": {
      "git_blob": "80ff31268e2ef613e0febb0f227fb531bfa7d0c8",
      "bytes": 1141,
      "sha256": "b1e6d87cebf50fff8a499a09c2d6448eb2ac4ebce2d2581874a4e9e28c47817c"
    },
    "peer": {
      "git_blob": "c4e86498541b4d8793fc246cf26c581e505d28ff",
      "bytes": 3041,
      "sha256": "fb10d8b5d595f98be4d5927a07a5ca3acd974f861b1aef427b5319f76ca8de87"
    },
    "postcheck": {
      "git_blob": "861d82abec98a2638b9899e699b6dd66bd32546a",
      "bytes": 2575,
      "sha256": "efbd41415b5aacfd9dd12dcac5b4f14fee376bc34c5b3bd5c30b4814ae34528f"
    }
  },
  "historical_native38_source": {
    "git_blob": "aafadb57176f594f08c7bb6fc3fc91d6e3d29221",
    "bytes": 395804,
    "sha256": "35682b35390fcb0bf82d6bc6185effc28fa9d8572cedd9742a7623523b5ddcdf"
  },
  "historical_native38_bindings": {
    "git_blob": "772291f1fdf432d00f365b7cde9c2b0b2e4950a8",
    "bytes": 113614,
    "sha256": "983d1122b9492beaff20d3a0be86efc20bf9e54eed2ba7947d65b1c8235f3a0a"
  },
  "historical_native38_input_map": {
    "git_blob": "9891035de0398b4da740f0519fd5c5c0530b3705",
    "bytes": 15970,
    "sha256": "5ad28e8c8224ca728cf17be35e2df0a5fc1989f7b3ead8a0e41a6611489f0135"
  },
  "retained_verifier": {
    "git_blob": "c7ad4c210e92d819036be52a8f743bfd6b0a48f5",
    "bytes": 385112,
    "sha256": "99a7a375c9bb24c1e03e1e73dcef114243a9ff2541dc42198209c5d18a39110d"
  },
  "original_provider_count": 203,
  "union_provider_count": 205,
  "prior_exclusion_count": 1146,
  "original_object_bytes": 113548136,
  "union_object_bytes": 116076432,
  "expected_counts": {
    "copied_providers": 203,
    "copied_object_bytes": 113548136,
    "new_sources": 6,
    "source_bytes": 67060,
    "drivers": 6,
    "driver_bytes": 9904,
    "public_types": 11,
    "ordered_audits": 11
  },
  "origin": {
    "run_id": 53275728977,
    "job_id": 164986580658,
    "head": "4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8",
    "stage": "5a0db073201d50167fff39c5c594681846f4e4ac",
    "attempt": 1,
    "run_number": 1
  },
  "actual_evidence": {
    "observation": {
      "git_blob": "f713c86235ea3ad0f1d38f6972f5d5f16be52e1f",
      "bytes": 96648,
      "sha256": "d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0"
    },
    "observer_input": {
      "git_blob": "cb3d2683d7c24d59dd193eea2506b8746b8d4958",
      "bytes": 42462,
      "sha256": "d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6"
    },
    "observer_receipt": {
      "git_blob": "93b71d10e8bee0267d78cca68e261368e350ceb2",
      "bytes": 4181,
      "sha256": "cea0e0d5363463b32ada8c80918013f3f514daec11076966b98b0803eff5f5bb"
    },
    "observer_entry": {
      "git_blob": "4783e75d8d7aed43c53402ed29ce18c79a5ef55d",
      "bytes": 1263,
      "sha256": "cdedad6e93554962e8798154141ae087098ec2470e715517be1c23e08c4513cf"
    },
    "member_readback": {
      "git_blob": "a5f4b3b40ecf8b0635e22d54f3264ce3543620d0",
      "bytes": 21077,
      "sha256": "0f8da4d392381dca070339edcf803e1c5b274ede3db9947f3bbb79413367eb11"
    },
    "custody": {
      "git_blob": "2e8955e7566e3c52d4103b524b9805469c33951d",
      "bytes": 3328,
      "sha256": "3f3f5b74a94901e5de1fddd44f13ecff5f330b066a4958b780e8d9386ae854ee"
    },
    "physical_commit": "bc9f769940675fea88691903ad510fb8ad4da4dd",
    "physical_stage_readback": {
      "git_blob": "52e3edd8b0428524618742ce85817102a5f6e770",
      "bytes": 27465,
      "sha256": "8b36455ec2f852383acdaf2b27b24c17d14273c99db00f66422a6c91cb572b1f"
    },
    "companion_stage_readback": {
      "git_blob": "b4680846b98f1a0c7260237fdbeace86136a8ee5",
      "bytes": 39384,
      "sha256": "61fe44aa38b895a73f9d1f2e24ba897220196ca64f528cb5c86830212eae5c92"
    },
    "raw_tree": "229e4fa7c46297cb188c4407b1bb2661659cbcdb",
    "raw_tree_metadata": {
      "git_blob": "f84375a7303f6f63861c70a4ee4a8e18ea44a7d4",
      "bytes": 19308,
      "sha256": "81c7ac8ed2df5aa5757e63b35d51bde4e120ca509ff36f9720428f8af88d5f62"
    },
    "original_log_entry": {
      "git_blob": "40e1d5d53104eb6f9dd1f2c88adff57854677baa",
      "bytes": 296,
      "sha256": "3f99f1c0f486bc3b76e892b964d0f928fcaddb6c8cb76f7bf3ece01c5726f1cd"
    },
    "original_log": {
      "git_blob": "acb0ce78516de25c3744f304b9f3946f4b6fc058",
      "bytes": 26949,
      "sha256": "020dd3eb9677d964b246dcd1abd3ca556c3b4143a786050bfa37c0c87dcec992"
    }
  },
  "actual_physical_checkpoint": {
    "commit": "bc9f769940675fea88691903ad510fb8ad4da4dd",
    "tree": "cfb80f119ede6b57a906bc7b1672b13870ba4157",
    "parent": "63b583b5a825d8fcc3d866aeb442012b5c7e2973",
    "paths": 142
  },
  "actual_companion_checkpoint": {
    "commit": "61d08dbeb69b49112e5dc6c8b862389da0fb39f4",
    "tree": "3514c3b46bb02b1089abc59beb8f515584c76694",
    "parent": "a73465b4c9013d627cd383fca8baa238ce55c911",
    "paths": 187
  },
  "actual_member_prefix": "research/checkpoints/494839-finite196-native39/original/",
  "actual_metadata_prefix": "research/checkpoints/494839-finite196-native39/",
  "observer_execution": {
    "actual_observer_invocations": 1,
    "complete_results": 1,
    "valid_results": 1,
    "original_job_log_requests": 1,
    "source_type_provider_invocations_by_observer": 0
  },
  "current_native39_publication_history": {
    "status": "ACTUAL_ROOT_PUBLICATION_COMPLETE_ORIGINAL_RUN_TERMINAL",
    "publisher_invocations": 1,
    "actual_native_activations": 1,
    "activation_receipt": {
      "git_blob": "6246b8d472fc9f4707ec24061a4a1aa5f111fac5",
      "bytes": 1098,
      "sha256": "2586e2b45c94a8b6de27048f56602c97a5dc9e05952a3eb7520f008638529be4"
    },
    "publisher_entry": {
      "git_blob": "a4e08d2d919bd7d794332299bf36de8de47d540d",
      "bytes": 1573,
      "sha256": "d5889cb6f4f308443cda84e162aac7dbb2384cfd9b3be178f025c1a352f279ab"
    },
    "publication_result": {
      "git_blob": "838fa33767d18dd9562d894101f8bbf7601b5710",
      "bytes": 349,
      "sha256": "d0294d27c2963ead727e666c349bb55599bfe9cb8f1f18437c0c293ebaa91123"
    },
    "initial_stage_checkpoint": "5a0db073201d50167fff39c5c594681846f4e4ac",
    "initial_stage_readback": {
      "git_blob": "9cbbfadd7d7524210b7f7158679d05c9f98e14fc",
      "bytes": 15007,
      "sha256": "08b68e35439e8427af429a6a984ac52fa5762515712718127d6f04c23dcff118"
    },
    "actual_activation_parent": "5a0db073201d50167fff39c5c594681846f4e4ac",
    "actual_activation_head": "4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8",
    "automatic_retry": false,
    "qualification": "Exact original publisher entry, separate result and receipt; no new publication is performed by this preparation."
  },
  "actual_complete_validation_preflight": {
    "status": "PASS_COMPLETE_PINNED_VALIDATION",
    "checker": {
      "git_blob": "7f95d310cd158f7b22ca43396bb70e9f56bef589",
      "bytes": 22305,
      "sha256": "1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"
    },
    "input": {
      "git_blob": "e6b86141aefce432ac69f8a7b5de55c1cb243772",
      "bytes": 120642,
      "sha256": "f8c35745fa01a0926600e4017b2b3ed91ccc81b1c6621ecbf86c77780d2de5be"
    },
    "interface": {
      "git_blob": "4d13a669dd857b3ed37f7edbafed1f041e78af27",
      "bytes": 2959,
      "sha256": "0de865a464ec4bfd0e44004bc23ba7b51aec41a2cfcd7c68858636d457ce542c"
    },
    "result": {
      "git_blob": "e62daa221e661cb63961d375f668e2a2dfb79890",
      "bytes": 405257,
      "sha256": "8dd0d82b3eb18d1aa6999a4bb11eb1d9f6a6616b9f82f79c3a907dfa10f2f8cb"
    },
    "receipt": {
      "git_blob": "3cdf2bdab136e3a369ff3442efa53cb2b72d0d21",
      "bytes": 4841,
      "sha256": "e7d0402914ff2810339a8de37b525a91d8642e80fa8d08f2792cdc1fc0980231"
    },
    "not_the_current_native_origin": true,
    "exact_current_controller": {
      "git_blob": "ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df",
      "bytes": 804086,
      "sha256": "afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe"
    },
    "exact_current_manifest": {
      "git_blob": "83c9073f215236cd82bf77551be30ace8cae495d",
      "bytes": 205934,
      "sha256": "2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22"
    },
    "qualification": "Real completed isolated CPython validation; the full subject module and mathematical compiler were not entered by this gate.",
    "envelope": {
      "git_blob": "d297b3d116969640d34aad0b3b4ee629e3daa9ef",
      "bytes": 1585,
      "sha256": "5240d722d069b9c7a8705421c7a4ea8c8acff2ca1a0ccff156a3c2ab7096514c"
    },
    "origin": {
      "run_id": 53275321598,
      "head": "3d1b16313f83e315cf95c9efbfbf340959b50673",
      "attempt": 1,
      "run_number": 1,
      "job_id": 164985320498
    },
    "documents": 398,
    "bytes": 46106998,
    "case": "fresh_native39_full_validation",
    "actual_helper_invocations": 1,
    "extracted_validate_inputs_invocations": 1,
    "original_gate_log_requests": 1,
    "failed_or_unvisited_sites": 0,
    "final_predicate_sites": 367,
    "final_require_evaluations": 2890,
    "network_adapter_calls": 0,
    "controller_main_invocations": 0,
    "Lean_invocations": 0,
    "provider_restores": 0,
    "runtime_installs": 0,
    "gate_route": "CLOSED_NO_REENTRY"
  },
  "actual_syntax_preflight": {
    "qualification": {
      "git_blob": "87f12c4b1bdc6dbd2d0b8b51419d5c023f4c7564",
      "bytes": 3824,
      "sha256": "6ba3cb6acc5cc57dd0d7091fc0dcca8ec6b0da942b95b24700e535c0cad80033"
    },
    "result": {
      "git_blob": "dc6d2b5df529bbcae61f3848a2f4388caa4f52ac",
      "bytes": 6482,
      "sha256": "0d8f104f69e6997b91895525d763727fd1cfd5e367d61bd23fd360d756b34ea3"
    },
    "receipt": {
      "git_blob": "f80a1aa9b1af847b1c04ce46932e455ae86a8541",
      "bytes": 1166,
      "sha256": "968ae284b1c221183ef8a59fca9ba87d4144967eaa34c9507e403211e3b3b431"
    },
    "comparisons": 38,
    "subject_module_executions": 0,
    "Lean_invocations": 0,
    "not_the_current_native_origin": true
  },
  "observer_static_review": {
    "checker": {
      "git_blob": "10763150a340c216eddee3f653c76450431a2ab4",
      "bytes": 13223,
      "sha256": "5eb7aaf0636c9952858ee7a97410d29d7ddce342d302f915c862f8136e960ced"
    },
    "input_map": {
      "git_blob": "c1982b1dfd69f34e5f7b7cc42b354299e7e54850",
      "bytes": 7089,
      "sha256": "20de33f62e47c316061a19eee2a644382093005e21b42a634ab1155f787df39f"
    },
    "checks": {
      "git_blob": "8c48a8438228aee4abc70e5c047a205e52ca7ebd",
      "bytes": 45210,
      "sha256": "cc4c90aa78e5d14a505069a43d95a8b46feee90adf5e49eec81183080b56f9d4"
    },
    "comparisons": 473
  },
  "control_publisher": {
    "git_blob": "fc22743f1fd773ec684749f8615f36a8f3855f60",
    "bytes": 5163,
    "sha256": "12ed87a5618b4e3387ccec3b5501866f560193caa30c8dc991ee84499ff3fdd9"
  },
  "actual_summary": {
    "admitted": 3,
    "consumed": 6,
    "rejected": 3,
    "source_rejected": 3,
    "held_source_objects": 0,
    "uninvoked": 0,
    "unresolved": 0,
    "no_source_entry": 0,
    "public_types": 5,
    "ordered_audits": 5,
    "new_object_bytes": 3289096
  },
  "preserved_history_keys": [
    "prior_native32_observer_history",
    "prior_native33_zero_entry_history",
    "prior_native34_observer_execution",
    "prior_native34_ratification",
    "prior_native34_closed_routes",
    "prior_native34_data_adopter_history",
    "prior_native34_publication_history",
    "prior_native35_zero_entry_history",
    "prior_native36_zero_entry_history",
    "historical_native34_input",
    "prior_native37_observer_execution",
    "prior_native37_ratification",
    "prior_native37_closed_routes",
    "prior_native37_data_adopter_history",
    "prior_native37_publication_history",
    "prior_native37_complete_validation_preflight",
    "historical_native37_input",
    "historical_native37_input_map",
    "historical_native37_input_readback",
    "prior_native32_observer_execution",
    "prior_native32_ratification",
    "prior_native32_data_adopter_history",
    "prior_native32_publication_history",
    "prior_native31_observer_execution",
    "prior_native31_ratification",
    "prior_native31_data_adopter_history",
    "prior_native31_publication_history",
    "prior_native30_observer_execution",
    "prior_native30_ratification",
    "prior_native30_data_adopter_history",
    "prior_native30_publication_history",
    "prior_native29_observer_execution",
    "prior_native29_ratification",
    "prior_native29_data_adopter_history",
    "prior_native29_publication_history",
    "prior_native28_observer_execution",
    "prior_native28_ratification",
    "prior_native28_data_adopter_history",
    "prior_native28_publication_history",
    "prior_native27_observer_execution",
    "prior_native27_ratification",
    "prior_native27_data_adopter_history",
    "prior_native27_publication_history",
    "prior_native26_observer_execution",
    "prior_native26_ratification",
    "prior_native26_data_adopter_history",
    "prior_native26_publication_history",
    "prior_native24_observer_execution",
    "prior_native24_ratification",
    "prior_native24_data_adopter_history",
    "prior_native24_publication_history",
    "prior_native25_zero_entry_history",
    "prior_native23_observer_execution",
    "prior_native23_ratification",
    "prior_native23_publication_history",
    "prior_native22_observer_execution",
    "prior_native22_ratification",
    "prior_native21_observer_execution",
    "prior_native21_ratification",
    "prior_native20_observer_execution",
    "prior_native20_ratification",
    "prior_native19_observer_execution",
    "prior_native19_ratification",
    "prior_native18_observer_execution",
    "prior_native18_ratification",
    "prior_native17_observer_execution",
    "prior_native17_ratification",
    "prior_native16_observer_execution",
    "prior_native16_observer_error_history",
    "prior_native16_ratification",
    "prior_native12_adoption",
    "prior_held_base_safety_adoption",
    "historical_native11_pre_entry"
  ],
  "records": {
    "prior_ratification": {
      "schema": "P196_NATIVE38_ROOT_RATIFICATION_V1",
      "status": "ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS",
      "prior_authority": {
        "providers198": {
          "git_blob": "48a45485177cff28e70bd2680792dee4f2c797cd",
          "bytes": 941324,
          "sha256": "0ac0632c0499267ea55be4bf3c67ac9b79d1bfcea083d94946ed3e44aa3a622c"
        },
        "current1137": {
          "git_blob": "515846d200c49c85ae5ffaa0242478ae18f7cd28",
          "bytes": 59167,
          "sha256": "b2880f1c5dab7410e1af0c545adb734bd1752295113b4deb8852f0e2ce4b0354"
        },
        "adoption37": {
          "git_blob": "0073d038944cbeb0fcccc1c230921d9e7c093cc6",
          "bytes": 158428,
          "sha256": "d2f6d9de5c5d10b418b95f1c081926e866f30d726ab4df8b2e5dbe6619f53156"
        },
        "ratification37": {
          "git_blob": "69b346ba5c663901e5eb73da2717a3b9cc0562a0",
          "bytes": 27473,
          "sha256": "ae0559c1878de013ac30c7ba790478bdcfb161e2763a9016a1b2674f50e50086"
        },
        "object_bytes": 109550152
      },
      "actual_authority": {
        "adoption": {
          "git_blob": "40beae33185cf5555ee5dd74b31c00fd40a6952f",
          "bytes": 205090,
          "sha256": "f0ffbf97163b736dfe9a1099c9679912aa2995e68ce7221f1f1af96d0df87045"
        },
        "current": {
          "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
          "bytes": 61108,
          "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
        },
        "providers": {
          "git_blob": "85805ef99f6c52c04b476dd08aebe3edbec3b36a",
          "bytes": 969994,
          "sha256": "52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b"
        }
      },
      "postcheck": {
        "git_blob": "f949bbcf1f44d636aaad725d8aaefae2d80ccda6",
        "bytes": 5755,
        "sha256": "b099d332f576918583db3db770ef7d5fc4a085d9f77e40f5f7041bebb79a88f2"
      },
      "adopter": {
        "source": {
          "git_blob": "aafadb57176f594f08c7bb6fc3fc91d6e3d29221",
          "bytes": 395804,
          "sha256": "35682b35390fcb0bf82d6bc6185effc28fa9d8572cedd9742a7623523b5ddcdf"
        },
        "bindings": {
          "git_blob": "772291f1fdf432d00f365b7cde9c2b0b2e4950a8",
          "bytes": 113614,
          "sha256": "983d1122b9492beaff20d3a0be86efc20bf9e54eed2ba7947d65b1c8235f3a0a"
        },
        "input_map": {
          "git_blob": "9891035de0398b4da740f0519fd5c5c0530b3705",
          "bytes": 15970,
          "sha256": "5ad28e8c8224ca728cf17be35e2df0a5fc1989f7b3ead8a0e41a6611489f0135"
        },
        "peer": {
          "git_blob": "30583dbdee09024e5c44b70c066ebf07023e4188",
          "bytes": 4130,
          "sha256": "50838b0090f1fe4b2953394ee0b8704c7f5b66eee6ee4c95d5fc2d5ae1637a76"
        },
        "entry": {
          "git_blob": "d7c4cb60ac2098468121cb6822035013829b990c",
          "bytes": 2454,
          "sha256": "0fe0e29005d59d24f96ccd9d26612e3e4033baf35459be2b37357dd9bdc22032"
        },
        "result": {
          "git_blob": "94c35cf8901d5ff751eb4711cd333579c24515e3",
          "bytes": 2760109,
          "sha256": "92396b8d3b75296e4ca02f57730a56fe590dea5742a51b650cde9058577776f6"
        },
        "receipt": {
          "git_blob": "f8662c4945657fbbb2cea8d04d4436b65bbb61ec",
          "bytes": 2056,
          "sha256": "a6f0ad61b4197b5a09ab13d434700718dcc28a9f80ba17b5075e5de9731aa5e7"
        },
        "actual_invocations": 1,
        "complete_results": 1,
        "valid_results": 1
      },
      "observer": {
        "result": {
          "git_blob": "82704e637aa51d06abc1155e2daaf76b3c85ce2d",
          "bytes": 164617,
          "sha256": "4f7bc4944d3808647dc89f40342ef4ade3bec8e23cab838c6dc78455112854d0"
        },
        "entry": {
          "git_blob": "1c6d38864f67d92f2a66e656d533c032afd5bf4f",
          "bytes": 1221,
          "sha256": "23544f46f780ad8c91f26856f509798c8d128712e9295283d6cc883bfb4328e6"
        },
        "peer": {
          "git_blob": "14d6afdda1ff42f9a1ca52f3fbac8e092a7e4385",
          "bytes": 2383,
          "sha256": "6fc07514c340131c8b68a90b1af97bc4668930f38d666c14ae95c26463f42490"
        },
        "receipt": {
          "git_blob": "6e87a2f7f426125c728dfdf6bd4df8b187b9a013",
          "bytes": 1818,
          "sha256": "0c56a75e1f3a5d3ba141af92ebee123615a244a9070e25a8dc9293aba064c2f2"
        },
        "actual_invocations": 1,
        "complete_results": 1,
        "valid_results": 1
      },
      "origin": {
        "run_id": 53265041620,
        "job_id": 164952460534,
        "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
        "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
        "attempt": 1,
        "run_number": 1
      },
      "actual_evidence": {
        "origin": {
          "run_id": 53265041620,
          "job_id": 164952460534,
          "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
          "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
          "attempt": 1,
          "run_number": 1
        },
        "observation": {
          "git_blob": "82704e637aa51d06abc1155e2daaf76b3c85ce2d",
          "bytes": 164617,
          "sha256": "4f7bc4944d3808647dc89f40342ef4ade3bec8e23cab838c6dc78455112854d0"
        },
        "observer_entry": {
          "git_blob": "1c6d38864f67d92f2a66e656d533c032afd5bf4f",
          "bytes": 1221,
          "sha256": "23544f46f780ad8c91f26856f509798c8d128712e9295283d6cc883bfb4328e6"
        },
        "observer_peer": {
          "git_blob": "14d6afdda1ff42f9a1ca52f3fbac8e092a7e4385",
          "bytes": 2383,
          "sha256": "6fc07514c340131c8b68a90b1af97bc4668930f38d666c14ae95c26463f42490"
        },
        "observer_receipt": {
          "git_blob": "6e87a2f7f426125c728dfdf6bd4df8b187b9a013",
          "bytes": 1818,
          "sha256": "0c56a75e1f3a5d3ba141af92ebee123615a244a9070e25a8dc9293aba064c2f2"
        },
        "current_members": 121,
        "current_bytes": 7427868,
        "whole_text_members": 109,
        "whole_binary_members": 12,
        "complete_member_readback": {
          "git_blob": "965b6266b2c23273325bafe7f9e8125732db68b9",
          "bytes": 7448,
          "sha256": "dca0f0d4cb4853630c5192f29f6338241958a2888cbda7e91ee368f3992033dc"
        },
        "original_checkpoint": {
          "commit": "0306594866c1ee64f9885885cc5c2287fb8c4460",
          "tree": "4b47645ef38ebdf35a679718f49d4419f7a35c5d",
          "parent": "04f3b9d7bf9c22cd04a04927cd2585f6b5fb3a82",
          "paths": 262
        },
        "companion_checkpoint": {
          "commit": "af15ed7076c89708a4375eb8f1eeeb33073da964",
          "tree": "22c32f85052e2f6f9ac5af27b2511dcd3a4de8fb",
          "parent": "96ce54285471d7cf05383d934220c0089052bbaa",
          "paths": 128
        },
        "raw_tree_metadata": {
          "git_blob": "a0e438e9f6afa35838ecec246b1d1e57bb25dac1",
          "bytes": 41713,
          "sha256": "468dd1fd3f60c7c60c60318dc5aa1ab896a51e18b41474174ab8215cf7c8c0dc"
        }
      },
      "counts": {
        "prior_providers": 198,
        "admitted": 5,
        "providers": 203,
        "entered": 9,
        "rejected": 4,
        "source_rejected": 2,
        "held_source_objects": 2,
        "held_source_object_bytes": 2528296,
        "uninvoked": 3,
        "unresolved": 0,
        "no_source_entry": 0,
        "exclusions": 1146,
        "new_public_types": 17,
        "new_ordered_audits": 17,
        "object_bytes": 113548136
      },
      "admitted": [
        {
          "index": 2,
          "module": "P196.OriginalMotifScalarTwoPrefixObstruction",
          "source": {
            "git_blob": "bad2754a97802472953df8258a299cea47b12cc3",
            "bytes": 16622,
            "sha256": "8c83b151ec2caca8bbab0611b9dd85c2a098e76db711b32cab0234eb809ca947"
          },
          "object": {
            "bytes": 948168,
            "git_blob": "babeb9bcc016356b46f9442e29fe9dc536acabad",
            "sha256": "9e1392f6a1d8009430e5367d3a5b7da4ab204c3af3707baf8f0729e1a7c82570"
          },
          "status": "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",
          "original_run": {
            "run_id": 53265041620,
            "job_id": 164952460534,
            "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
            "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
            "attempt": 1,
            "run_number": 1
          },
          "public_types": 3,
          "ordered_source_audits": [
            "P196.OriginalMotifScalarTwoPrefixObstruction.ScalarTwoPrefix",
            "P196.OriginalMotifScalarTwoPrefixObstruction.scalar_two_prefix_step",
            "P196.OriginalMotifScalarTwoPrefixObstruction.returned_scalar_no_two_prefix"
          ],
          "ordered_type_audits": [
            "P196.OriginalMotifScalarTwoPrefixObstruction.ScalarTwoPrefix",
            "P196.OriginalMotifScalarTwoPrefixObstruction.scalar_two_prefix_step",
            "P196.OriginalMotifScalarTwoPrefixObstruction.returned_scalar_no_two_prefix"
          ],
          "printed_axioms": [
            {
              "declaration": "P196.OriginalMotifScalarTwoPrefixObstruction.ScalarTwoPrefix",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifScalarTwoPrefixObstruction.scalar_two_prefix_step",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifScalarTwoPrefixObstruction.returned_scalar_no_two_prefix",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            }
          ],
          "driver": {
            "git_blob": "f59eae67552280e69e6b06cd8b05cde0f940b557",
            "bytes": 1420,
            "sha256": "3006da05a2f3349cd8b74d7e673631cf2cbfa77aeef55e63dff1c22bb177df76"
          },
          "evidence": {
            "consumed": {
              "git_blob": "c466f56fd8e739a59ef35b14f56f053a91fb42b7",
              "bytes": 3017,
              "sha256": "42248e957afa739a7457e504563788dab2cdb435aa049c3f725470c27cebf53f"
            },
            "started": {
              "git_blob": "00dadb95e7171ee54c1fcc4d633e060a81a820a1",
              "bytes": 380,
              "sha256": "14ccae204b4fc223c6610fbe7a836a3dc16d5a929b81245225c8d21d289e813e"
            },
            "source_receipt": {
              "git_blob": "5887f15cdce85f13bf6923dbaf86de581dde2e9f",
              "bytes": 1719,
              "sha256": "9b0327c026cb54fc9334114a009faa6ec27e55f5e59e3a93ec559c483c8bd0bf"
            },
            "qualified_receipt": {
              "git_blob": "7116f3514fb6009d78fcf4cca9586ebcefb584f6",
              "bytes": 4222,
              "sha256": "bed2080bca097743b6e0877f3da4d784fdacc583a44fbfad545cfdd2911cbb6d"
            },
            "source_stdout": {
              "git_blob": "8332199409389d38141701ec3ae2b657ecf26268",
              "bytes": 510,
              "sha256": "62ad11944e94836f9486901be6b5443123a6454ef4d1ed3be319bd712bf0a745"
            },
            "source_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "type_entry": {
              "git_blob": "c99d37e1e8b20428bccc78743a5ddb12898d17fa",
              "bytes": 830,
              "sha256": "70177cf79cbe4cea03402ba8488e5eb816600c794f348f2df4561b8302e4347a"
            },
            "type_receipt": {
              "git_blob": "9c9ec942ea6609382202012377f0315e9fc4d827",
              "bytes": 1836,
              "sha256": "16c45a61138d89c9cb3a32b71663f3d39cbc55fbaa0d24b070ba02d34a0015b2"
            },
            "type_stdout": {
              "git_blob": "272e55792eaca00ac59dff71108b1f79fa73cc0b",
              "bytes": 2070,
              "sha256": "96a15467da679b11da88d9d7ffe145c7122e3bdef96abf2280f0620356da07a5"
            },
            "type_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            }
          },
          "object_member": {
            "path": "source_2/OriginalMotifScalarTwoPrefixObstruction.olean",
            "pin": {
              "git_blob": "babeb9bcc016356b46f9442e29fe9dc536acabad",
              "bytes": 948168,
              "sha256": "9e1392f6a1d8009430e5367d3a5b7da4ab204c3af3707baf8f0729e1a7c82570"
            }
          },
          "type_object_member": {
            "path": "source_2_public_types/Audit.olean",
            "pin": {
              "git_blob": "fe514c6e05a95b6779b4f7822b5a2d565613eee4",
              "bytes": 17344,
              "sha256": "237985ed6678ce2478ffef147a1fb60c58fbee2aa64664195d39fb61e6ebd71c"
            }
          },
          "scope": "Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.",
          "source_peer": {
            "git_blob": "2b384ae2de218bff563a607f6accedeb3363de6a",
            "bytes": 3162,
            "sha256": "cdb376854a25f99f3c5b32c10b1f1cfde1f1ea3b3dfebe4433e0c400a45a8694"
          },
          "source_API": {
            "git_blob": "e7f4edee6693d24e5741dd366b269ad3e265d8b2",
            "bytes": 143237,
            "sha256": "fd47263902859bd1cb0ccc54f3f5f8ddc52df32f7bc0f0b935ac97bcd1daa573"
          },
          "imports": [
            "P196.OriginalMotifScalarRightStockPositive"
          ]
        },
        {
          "index": 3,
          "module": "P196.OriginalMotifNineCapWindow",
          "source": {
            "git_blob": "db02d08451deb1f17a8f8e03e57fe1c2ff304274",
            "bytes": 14161,
            "sha256": "fece3b60e688d28dc8df12c095151c20c8fedfdc46769539a625521916a3cd8c"
          },
          "object": {
            "bytes": 756120,
            "git_blob": "8ed10c9518262f9afccad1e36b1fe607f76d4089",
            "sha256": "ea46ef7e51c82ff6ecf5b2ed3f02885dbe33ee689885f1f6dedaeaf2562219c9"
          },
          "status": "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",
          "original_run": {
            "run_id": 53265041620,
            "job_id": 164952460534,
            "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
            "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
            "attempt": 1,
            "run_number": 1
          },
          "public_types": 7,
          "ordered_source_audits": [
            "P196.OriginalMotifNineCapWindow.capWidth",
            "P196.OriginalMotifNineCapWindow.observedNines",
            "P196.OriginalMotifNineCapWindow.observedCore",
            "P196.OriginalMotifNineCapWindow.observedWeight",
            "P196.OriginalMotifNineCapWindow.edge_right_cap_width",
            "P196.OriginalMotifNineCapWindow.nine_output_prefix_split",
            "P196.OriginalMotifNineCapWindow.nine_cap_window_sound"
          ],
          "ordered_type_audits": [
            "P196.OriginalMotifNineCapWindow.capWidth",
            "P196.OriginalMotifNineCapWindow.observedNines",
            "P196.OriginalMotifNineCapWindow.observedCore",
            "P196.OriginalMotifNineCapWindow.observedWeight",
            "P196.OriginalMotifNineCapWindow.edge_right_cap_width",
            "P196.OriginalMotifNineCapWindow.nine_output_prefix_split",
            "P196.OriginalMotifNineCapWindow.nine_cap_window_sound"
          ],
          "printed_axioms": [
            {
              "declaration": "P196.OriginalMotifNineCapWindow.capWidth",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifNineCapWindow.observedNines",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifNineCapWindow.observedCore",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifNineCapWindow.observedWeight",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifNineCapWindow.edge_right_cap_width",
              "axioms": [
                "propext",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifNineCapWindow.nine_output_prefix_split",
              "axioms": [
                "propext",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifNineCapWindow.nine_cap_window_sound",
              "axioms": [
                "propext",
                "Quot.sound"
              ]
            }
          ],
          "driver": {
            "git_blob": "de0ee556bc9794630d1d913fd41e5defd6613968",
            "bytes": 3016,
            "sha256": "07f78679612ae1c44f809b769758366332b2c0532c5f352b213d3919b4d057d7"
          },
          "evidence": {
            "consumed": {
              "git_blob": "5ceffe69c9fe46ac2299450d7d80f77baef3024e",
              "bytes": 3310,
              "sha256": "5039ad4fc4f87223fd367384b0e5a7e4e834abe69c8b581ecf8f9b767e01d1c8"
            },
            "started": {
              "git_blob": "6ef4779e8b965d0d029918d60841155ac110447d",
              "bytes": 367,
              "sha256": "9a5c3d3649c3bd52af8e2f4e25ee887e2e58e910084555095ba1a1398c07f921"
            },
            "source_receipt": {
              "git_blob": "102b9deaec5be0940ee7041e44a59715c1dff8ff",
              "bytes": 2060,
              "sha256": "d8fac8fc785521ebfa1b6c3cfb2c8c7a063e6e68e993f116edfe2923a084aa6c"
            },
            "qualified_receipt": {
              "git_blob": "957e6b1bf7bd6a4580c18ff4626bb05652d6c2ad",
              "bytes": 4957,
              "sha256": "3bfb9382f9158014cf455e01fb84fff14c8fb6d9906b23858d76824192b55b06"
            },
            "source_stdout": {
              "git_blob": "7b4cd3e2076bf2753610ad0c0dd9898331b0b603",
              "bytes": 600,
              "sha256": "1fe3865c289825ecf2c38acbfe6a547925bf09899b1e0a7b416bc8a466d3eb38"
            },
            "source_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "type_entry": {
              "git_blob": "7db89ee722a600346a8e0650fcd9eeebdc827335",
              "bytes": 817,
              "sha256": "4a183d7922036e2db77682f8ac210d3c25f7e1329b139f89c09154dbebe971b9"
            },
            "type_receipt": {
              "git_blob": "3e67b0eb7296bd4bc9fda035152bcea927927833",
              "bytes": 2175,
              "sha256": "b698e8ddb1dc238cd533293fa584182dda74b18253612ab0915fdeb12b8eb05e"
            },
            "type_stdout": {
              "git_blob": "7b4cd3e2076bf2753610ad0c0dd9898331b0b603",
              "bytes": 600,
              "sha256": "1fe3865c289825ecf2c38acbfe6a547925bf09899b1e0a7b416bc8a466d3eb38"
            },
            "type_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            }
          },
          "object_member": {
            "path": "source_3/OriginalMotifNineCapWindow.olean",
            "pin": {
              "git_blob": "8ed10c9518262f9afccad1e36b1fe607f76d4089",
              "bytes": 756120,
              "sha256": "ea46ef7e51c82ff6ecf5b2ed3f02885dbe33ee689885f1f6dedaeaf2562219c9"
            }
          },
          "type_object_member": {
            "path": "source_3_public_types/Audit.olean",
            "pin": {
              "git_blob": "b65afce40d902de45a0a76cbfc3d5eca1a42bb9b",
              "bytes": 17336,
              "sha256": "fa7e2df011e2b2fc55bb2d002cea2d277f109b9f14f07ac0a462ba9995234f90"
            }
          },
          "scope": "Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.",
          "source_peer": {
            "git_blob": "e4263c6a8be187870c4e1add6b4f699cbab772ac",
            "bytes": 2491,
            "sha256": "5fb9e8cae661e50f5f832a57178ac4160931b980216b7200a91e4c8f2930cc66"
          },
          "source_API": {
            "git_blob": "de5b917c69fc77c1b17a11ec89ef38cfe0e3353c",
            "bytes": 284703,
            "sha256": "34376159f65cf10dc30e54e2dab743ab73e8c5c1346e4437dbb2669d4274b0e9"
          },
          "imports": [
            "P196.OriginalMotifNineRightCore",
            "P196.OriginalMotifCycleSign"
          ]
        },
        {
          "index": 5,
          "module": "P196.OriginalMotifNineCapWindowReset",
          "source": {
            "git_blob": "f4d077dc7ea489a214806c4676fa45fba50aa056",
            "bytes": 5478,
            "sha256": "6df546e5d63ceaddda7236ccbeab999cd3180d06e25cd813319313d392e8a06c"
          },
          "object": {
            "bytes": 460064,
            "git_blob": "6ea995237fea643434a2b3eab6f870982d39288b",
            "sha256": "3201e3765baae9044a35074e8631517a1c51d0628a4549d2501f914f70ed4cf6"
          },
          "status": "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",
          "original_run": {
            "run_id": 53265041620,
            "job_id": 164952460534,
            "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
            "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
            "attempt": 1,
            "run_number": 1
          },
          "public_types": 2,
          "ordered_source_audits": [
            "P196.OriginalMotifNineCapWindowReset.nine_all_nine_prefix_reset",
            "P196.OriginalMotifNineCapWindowReset.nine_cap_window_reset"
          ],
          "ordered_type_audits": [
            "P196.OriginalMotifNineCapWindowReset.nine_all_nine_prefix_reset",
            "P196.OriginalMotifNineCapWindowReset.nine_cap_window_reset"
          ],
          "printed_axioms": [
            {
              "declaration": "P196.OriginalMotifNineCapWindowReset.nine_all_nine_prefix_reset",
              "axioms": [
                "propext",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifNineCapWindowReset.nine_cap_window_reset",
              "axioms": [
                "propext",
                "Quot.sound"
              ]
            }
          ],
          "driver": {
            "git_blob": "3cc5ba1db506ae8611c8ca8be92620385214a702",
            "bytes": 2367,
            "sha256": "4c6fc0e6dff4f19756cb823cab7eda97dec3cdb97f48773b907cfdd30afbbf40"
          },
          "evidence": {
            "consumed": {
              "git_blob": "f6b71d0404eb40d393e1a970a6f38e0bfee5b9f7",
              "bytes": 2808,
              "sha256": "35dcd6c37d60143d4a149072f2e350c99dc7f2c7e525ffc8f1c81444eaf359b6"
            },
            "started": {
              "git_blob": "4b57b304d04115c112a55e260e7e697bee7a8547",
              "bytes": 371,
              "sha256": "3c8daa43d6c47de06b1094a712563da371d73ea122f28a2d7154ce10a1242433"
            },
            "source_receipt": {
              "git_blob": "dcd23d3ab6f61a3ccb4c34afdffd994e54423717",
              "bytes": 1517,
              "sha256": "f52bcea4c428a760cda10ddea30d3299ad608ae29e4c231eea5e113323406f54"
            },
            "qualified_receipt": {
              "git_blob": "e4507e326679d85716c5e30e29af3706a6ee0a32",
              "bytes": 3784,
              "sha256": "4249323d007840f29de58801be92f978770d881e797b4f1dbe2664b6a2dc2935"
            },
            "source_stdout": {
              "git_blob": "d59509bff3972ee0231ef2e49b468463da6b7b83",
              "bytes": 209,
              "sha256": "cf13cf8b986b14b790f83a615f9c2a0c2c313144fd4f804a8911a5ae2ee57ad2"
            },
            "source_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "type_entry": {
              "git_blob": "ff8e29f6c5153873f4babf86a79a3f56b33b258c",
              "bytes": 822,
              "sha256": "4da9cbfad2867b67a5ffbae2a261993a483441946cbf2233756aed9e1c66cdde"
            },
            "type_receipt": {
              "git_blob": "bd692f97536113f32fc6a4d49915827642b2233d",
              "bytes": 1633,
              "sha256": "e7f3c77c889110c4d2d971fce34eb3c38a4cf0bb4c5c8700a299bd623bf628d2"
            },
            "type_stdout": {
              "git_blob": "d59509bff3972ee0231ef2e49b468463da6b7b83",
              "bytes": 209,
              "sha256": "cf13cf8b986b14b790f83a615f9c2a0c2c313144fd4f804a8911a5ae2ee57ad2"
            },
            "type_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            }
          },
          "object_member": {
            "path": "source_5/OriginalMotifNineCapWindowReset.olean",
            "pin": {
              "git_blob": "6ea995237fea643434a2b3eab6f870982d39288b",
              "bytes": 460064,
              "sha256": "3201e3765baae9044a35074e8631517a1c51d0628a4549d2501f914f70ed4cf6"
            }
          },
          "type_object_member": {
            "path": "source_5_public_types/Audit.olean",
            "pin": {
              "git_blob": "16b15cbc82bae31be300f1302998da63602ecfc0",
              "bytes": 17336,
              "sha256": "dba21b7cc735baf35b4372add2690db61fc73aae52509d3d91c9f8ff1680c408"
            }
          },
          "scope": "Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.",
          "source_peer": {
            "git_blob": "e9b72918c169f3b9ae20cbf04ef62aac97a4e1f2",
            "bytes": 1925,
            "sha256": "7dbce53a59524cbb738ba1e88acec002855ccbf50a14b38448f13eb55ef7b02c"
          },
          "source_API": {
            "git_blob": "d189eadeac82df32f647e87e1fc203e4e4bb88d8",
            "bytes": 136946,
            "sha256": "a97bd2ce7c55f045a9a553fd8928c0e57ef8231c7b6ad83a27e40e6acb7d1850"
          },
          "imports": [
            "P196.OriginalMotifNineCapWindow",
            "P196.OriginalMotifNineCoreBirth"
          ]
        },
        {
          "index": 6,
          "module": "P196.OriginalMotifRawSplitPotential",
          "source": {
            "git_blob": "e735f77fae3712e2d885d2034f240f2ecfc33839",
            "bytes": 5724,
            "sha256": "8432b31dac31d43b14b836c2186583ea5d536aaa744619159006be977f669ae8"
          },
          "object": {
            "bytes": 443304,
            "git_blob": "de67684b364933357cdebe947690d569875b584c",
            "sha256": "4a17f156882c5a01f0fe414a101a52f2d333d854b62865aacb5d83a60e5e20e9"
          },
          "status": "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",
          "original_run": {
            "run_id": 53265041620,
            "job_id": 164952460534,
            "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
            "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
            "attempt": 1,
            "run_number": 1
          },
          "public_types": 3,
          "ordered_source_audits": [
            "P196.OriginalMotifRawSplitPotential.rawSplitPotential",
            "P196.OriginalMotifRawSplitPotential.raw_split_potential_bounds",
            "P196.OriginalMotifRawSplitPotential.raw_split_potential_transport"
          ],
          "ordered_type_audits": [
            "P196.OriginalMotifRawSplitPotential.rawSplitPotential",
            "P196.OriginalMotifRawSplitPotential.raw_split_potential_bounds",
            "P196.OriginalMotifRawSplitPotential.raw_split_potential_transport"
          ],
          "printed_axioms": [
            {
              "declaration": "P196.OriginalMotifRawSplitPotential.rawSplitPotential",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifRawSplitPotential.raw_split_potential_bounds",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifRawSplitPotential.raw_split_potential_transport",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            }
          ],
          "driver": {
            "git_blob": "fe23433c77dc7b5356c940cecf3817e1204d9d7b",
            "bytes": 1342,
            "sha256": "2c3d93ae2a5659360abb16edf13abee6a69d3903d9a8d241c1b21c125b556ca2"
          },
          "evidence": {
            "consumed": {
              "git_blob": "d68940b4ca07409940ff8fd2c5de6a89ac5d83bc",
              "bytes": 2903,
              "sha256": "d6adaa2c457a550351d6392ff60b148be93f967aa64480fe59c7cb1f642c63f6"
            },
            "started": {
              "git_blob": "2efb0895bfa2c6d7a77aa192d34f2a7ac3751395",
              "bytes": 370,
              "sha256": "a81559aed20d42494dc7d9ec3b6f772abfa001cbe62c39fffc1ca6270ec55ad7"
            },
            "source_receipt": {
              "git_blob": "b8d4c25c6327efc68491d193a7c5be4852939461",
              "bytes": 1687,
              "sha256": "5fb153ea91bb6fc22c0cb9019b2baff7e446818e24ec38aee2eafb12c0a6eb57"
            },
            "qualified_receipt": {
              "git_blob": "0edc6c61b763c4197b9cd1e67797c98a25d70b99",
              "bytes": 4149,
              "sha256": "18f2c62a268fa8a79af213d0e82ae38ef76a8f0bf4cc9d802f82ff2cf93a0768"
            },
            "source_stdout": {
              "git_blob": "49c7dea448ab44decc1942ff81d3de992ff98dda",
              "bytes": 341,
              "sha256": "63ddddfe64e77ee8c45a59619670e250daf029e91db10ff348d0c4219957ef4a"
            },
            "source_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "type_entry": {
              "git_blob": "732f88d723e75af159fc3e6958b2e2c6c4e9740e",
              "bytes": 821,
              "sha256": "911d2f5bf6874740251f44898ef7000e8a794ff32356cf89db03f4a0e22e0986"
            },
            "type_receipt": {
              "git_blob": "ab3c5b32c92d22b55551e1faef57129e097cc759",
              "bytes": 1805,
              "sha256": "65ee966dca278c968bd34916f87d535c9cf8406a40ab46642dc389832f10a913"
            },
            "type_stdout": {
              "git_blob": "49c7dea448ab44decc1942ff81d3de992ff98dda",
              "bytes": 341,
              "sha256": "63ddddfe64e77ee8c45a59619670e250daf029e91db10ff348d0c4219957ef4a"
            },
            "type_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            }
          },
          "object_member": {
            "path": "source_6/OriginalMotifRawSplitPotential.olean",
            "pin": {
              "git_blob": "de67684b364933357cdebe947690d569875b584c",
              "bytes": 443304,
              "sha256": "4a17f156882c5a01f0fe414a101a52f2d333d854b62865aacb5d83a60e5e20e9"
            }
          },
          "type_object_member": {
            "path": "source_6_public_types/Audit.olean",
            "pin": {
              "git_blob": "6782700f073845ba1135223b0c21cc449bd35c0b",
              "bytes": 17336,
              "sha256": "b0e524c06abd0f8630ddac1c149b3154b9fe5e8e3eeffa0b2e074ef4baa7ad7d"
            }
          },
          "scope": "Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.",
          "source_peer": {
            "git_blob": "c0ddc53f3d78bb25c3d097e3357d39a418d5e5db",
            "bytes": 2472,
            "sha256": "86afa76246f3c0fe2da07619a4c366fb4e04f05dafe400e2487d2ad1390b3bf9"
          },
          "source_API": {
            "git_blob": "82c361241fadc2c55809fdf6b6820af104f2eb9b",
            "bytes": 43632,
            "sha256": "2d28581b414c40fbe35c20f9eb86fdbb931ae07f7c533431c78365a2d595ec65"
          },
          "imports": [
            "Std",
            "Lean.Elab.Tactic.Omega"
          ]
        },
        {
          "index": 7,
          "module": "P196.OriginalMotifNineRawCapWindow",
          "source": {
            "git_blob": "9ad2e32e7acfd4de899b7b86146e6dca6916fc8c",
            "bytes": 13766,
            "sha256": "70dcb3d7e1579a8c7db6b33c4303f547a2ead3a162bd5ba7d52ce7ded695f507"
          },
          "object": {
            "bytes": 1390328,
            "git_blob": "a25f51f96cebed6260d7021d46eb4b6416aadd40",
            "sha256": "9e9af7511ea0c290a7d7f15e0590845cdd3bf0686d77af2288216b6ecb289179"
          },
          "status": "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS",
          "original_run": {
            "run_id": 53265041620,
            "job_id": 164952460534,
            "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
            "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
            "attempt": 1,
            "run_number": 1
          },
          "public_types": 2,
          "ordered_source_audits": [
            "P196.OriginalMotifNineRawCapWindow.rawThreeOutput",
            "P196.OriginalMotifNineRawCapWindow.nine_raw_cap_window_sound"
          ],
          "ordered_type_audits": [
            "P196.OriginalMotifNineRawCapWindow.rawThreeOutput",
            "P196.OriginalMotifNineRawCapWindow.nine_raw_cap_window_sound"
          ],
          "printed_axioms": [
            {
              "declaration": "P196.OriginalMotifNineRawCapWindow.rawThreeOutput",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifNineRawCapWindow.nine_raw_cap_window_sound",
              "axioms": [
                "propext",
                "Quot.sound"
              ]
            }
          ],
          "driver": {
            "git_blob": "fbec6f1ea13789bd2154101d91fa7bf4a519ac83",
            "bytes": 2950,
            "sha256": "4b2668ae33d23b7c2acfa0dfb0cd40cbc9acbac76cd6e8851218f2b13b6de747"
          },
          "evidence": {
            "consumed": {
              "git_blob": "b50306dd7f75d589d7fbf7532d9bc2a9d4ae0d18",
              "bytes": 2735,
              "sha256": "08377ca7ed1e4f9f23978b4a9f169ac00407363fd1917c6f8b0dacf1ef79d650"
            },
            "started": {
              "git_blob": "1e9344b7a198547af6c359330f4e94e4067791b7",
              "bytes": 370,
              "sha256": "0fa83fe9c6a7ab5b6c0115283497d672a69bcda7248287ab42a15b641f4e60f8"
            },
            "source_receipt": {
              "git_blob": "05b5f7e48544c180504d6afd9659d659323be6f4",
              "bytes": 1458,
              "sha256": "52d20eac3b29c919e3729b5476cda14fb04bfafe6984f682d80c8719a07bc73c"
            },
            "qualified_receipt": {
              "git_blob": "8b4ac4fdbc0ad860792a52266e9187b3fdf3035d",
              "bytes": 3652,
              "sha256": "38a347198b9b4727470bab20a82ac1561b36ef866234b923e20a640aff5be087"
            },
            "source_stdout": {
              "git_blob": "4a5d6a9f8912e432ca5c806d843f68ea3d3ea3f9",
              "bytes": 324,
              "sha256": "f154987ee3e1539d585da4b8aa268db23ab643604d83fb4fabce72a545d4740f"
            },
            "source_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            },
            "type_entry": {
              "git_blob": "b073447fad9e5382d79c686eb694ceac1b3bf27c",
              "bytes": 820,
              "sha256": "897ab8f4ac3d5c09242e0f49e8ed6d47b52f9917828d1a7210d1061de2f2b0d5"
            },
            "type_receipt": {
              "git_blob": "30bbfaa11ba0f76e85bf55bec0328d8845c38a82",
              "bytes": 1573,
              "sha256": "cd4df3d9ff7813de8c2dd1dfb6f4d2d4c0ba9cd0fbce0f5e164788baf938f2ca"
            },
            "type_stdout": {
              "git_blob": "9c31dea5ad519baa4362e5e3ae726a7eec6032f3",
              "bytes": 186,
              "sha256": "75383b7f8c66d5a9659ded0ce02cd308db119d5d2cf2f593e4a7d86983e472a4"
            },
            "type_stderr": {
              "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
              "bytes": 0,
              "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            }
          },
          "object_member": {
            "path": "source_7/OriginalMotifNineRawCapWindow.olean",
            "pin": {
              "git_blob": "a25f51f96cebed6260d7021d46eb4b6416aadd40",
              "bytes": 1390328,
              "sha256": "9e9af7511ea0c290a7d7f15e0590845cdd3bf0686d77af2288216b6ecb289179"
            }
          },
          "type_object_member": {
            "path": "source_7_public_types/Audit.olean",
            "pin": {
              "git_blob": "28f68bb852a23327de509c9b23d3d0afa82c269d",
              "bytes": 17336,
              "sha256": "46f1f70c816ad3dfbc0617b4d48215764736648dedbc35370a2e195c67654bf9"
            }
          },
          "scope": "Actual Lean4.19 source plus exact imported complete public types; original definitions and dependency scopes unchanged.",
          "source_peer": {
            "git_blob": "ef80e613edfd0dbc766039a58cc371b819f82294",
            "bytes": 3438,
            "sha256": "d42d4fc82e13a9d983300194670a9575307bfd01ff1d7a4469f3fa83618a5e44"
          },
          "source_API": {
            "git_blob": "509494cad4084688e1d49f0fa9d010c5eeab4fcc",
            "bytes": 247919,
            "sha256": "579a59e88f620cd2c315a840a9fa6f9f0494a29990073b3d75d7d6c1f9f896eb"
          },
          "imports": [
            "P196.OriginalMotifNineCapWindowReset"
          ]
        }
      ],
      "rejected": [
        {
          "index": 0,
          "module": "P196.OriginalMotifScalarMinimumStockReset",
          "source": {
            "git_blob": "5576d54f0f3993679455ff7969753b19bb5c1b36",
            "bytes": 31343,
            "sha256": "7da6635f452ae2a0551338340ca0f5485a2648e58a4f0549d3aecab6f74aed35"
          },
          "status": "SOURCE_PASS_TYPE_REJECTED",
          "consumed": true,
          "held_object": {
            "bytes": 1728832,
            "git_blob": "a713f30f2e3e6ad099f0e921161f369efa413312",
            "sha256": "e9c82680154e47b7f7e0bb14589dc6a59c350f7b5c78ebb21b7630608c578dc3"
          },
          "admitted": false
        },
        {
          "index": 1,
          "module": "P196.OriginalMotifScalarNonresetAnchor",
          "source": {
            "git_blob": "a0a9b2125dd89e8891420cf595988be8e808435e",
            "bytes": 18037,
            "sha256": "1c77cd6ca353a6bc10cd1fcddb950fc86a6ba3a73faabbe89c5e347ab2306db4"
          },
          "status": "SOURCE_PASS_TYPE_REJECTED",
          "consumed": true,
          "held_object": {
            "bytes": 799464,
            "git_blob": "7e884e1b23f1440f1d3b0db34773c99640fefa6f",
            "sha256": "a8d47dbe502208d88d238a0a135f53d38340c143b0b2ef04781ac4cfcfd957d7"
          },
          "admitted": false
        },
        {
          "index": 8,
          "module": "P196.OriginalMotifScalarAliasLanguage",
          "source": {
            "git_blob": "a858d5a800fd17ba8c1aac5a6325294e3fce04f7",
            "bytes": 18775,
            "sha256": "32454741e070ead97bef56589fd61bd65e08a58d7cde23d86e0305fbf718f7dc"
          },
          "status": "SOURCE_REJECTED",
          "consumed": true,
          "admitted": false
        },
        {
          "index": 9,
          "module": "P196.OriginalMotifScalarAliasPrefix",
          "source": {
            "git_blob": "43a26c57350a8e77ffe3ff9156b3d1e1a6412263",
            "bytes": 13929,
            "sha256": "a8beafd4bb2ee5f95cb4cb8b6c1ba28c404b263569c0a183fad4e9691c88d65a"
          },
          "status": "SOURCE_REJECTED",
          "consumed": true,
          "admitted": false
        }
      ],
      "held_source_objects": [
        {
          "index": 0,
          "module": "P196.OriginalMotifScalarMinimumStockReset",
          "source": {
            "git_blob": "5576d54f0f3993679455ff7969753b19bb5c1b36",
            "bytes": 31343,
            "sha256": "7da6635f452ae2a0551338340ca0f5485a2648e58a4f0549d3aecab6f74aed35"
          },
          "object": {
            "bytes": 1728832,
            "git_blob": "a713f30f2e3e6ad099f0e921161f369efa413312",
            "sha256": "e9c82680154e47b7f7e0bb14589dc6a59c350f7b5c78ebb21b7630608c578dc3"
          },
          "driver": {
            "git_blob": "12595008b0a4c6cea6c1428755853e732e381ae4",
            "bytes": 1297,
            "sha256": "e610c6414245cf794300702f3c012e2768178272816ef035072b13c091ad3e0e"
          },
          "required_public_types": 1,
          "ordered_audits": [
            "P196.OriginalMotifScalarMinimumStockReset.returned_scalar_minimum_stock_nonreset"
          ],
          "source_receipt": {
            "git_blob": "08ffb1d0c4ca9d09a1fa89865538b9b1fe651eda",
            "bytes": 1407,
            "sha256": "e75e6f8f8659cdd0a70c5713de97b378f144ae65a508e4af33f7736ec73fab89"
          },
          "type_receipt": {
            "git_blob": "e40399e1e5c824fd7682dd079cf4acfddb0a062b",
            "bytes": 1288,
            "sha256": "56a270deb95dcdae0f3cd2b56bf195c98f5787578909529c07cc9bfa3b94befa"
          },
          "qualified_receipt": {
            "git_blob": "07978c785218878d04bd5c940fb8762fc7669f6b",
            "bytes": 3314,
            "sha256": "01ea8f19b6ed895a14c4f285160b54fdb1288f3e361a5479d3403abf6d6855ed"
          },
          "printed_source_axioms": [
            {
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ],
              "declaration": "P196.OriginalMotifScalarMinimumStockReset.returned_scalar_minimum_stock_nonreset"
            }
          ],
          "original_run": {
            "run_id": 53265041620,
            "job_id": 164952460534,
            "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
            "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
            "attempt": 1,
            "run_number": 1
          },
          "disposition": {
            "index": 0,
            "module": "P196.OriginalMotifScalarMinimumStockReset",
            "source": {
              "git_blob": "5576d54f0f3993679455ff7969753b19bb5c1b36",
              "bytes": 31343,
              "sha256": "7da6635f452ae2a0551338340ca0f5485a2648e58a4f0549d3aecab6f74aed35"
            },
            "status": "SOURCE_PASS_TYPE_REJECTED",
            "consumed": true,
            "held_object": {
              "bytes": 1728832,
              "git_blob": "a713f30f2e3e6ad099f0e921161f369efa413312",
              "sha256": "e9c82680154e47b7f7e0bb14589dc6a59c350f7b5c78ebb21b7630608c578dc3"
            },
            "admitted": false
          },
          "admitted": false,
          "source_consumed": true,
          "source_replay_authorized": false,
          "qualification": "Original source PASS; imported type driver failure. Held outside provider authority; separate TYPE-ONLY qualification required."
        },
        {
          "index": 1,
          "module": "P196.OriginalMotifScalarNonresetAnchor",
          "source": {
            "git_blob": "a0a9b2125dd89e8891420cf595988be8e808435e",
            "bytes": 18037,
            "sha256": "1c77cd6ca353a6bc10cd1fcddb950fc86a6ba3a73faabbe89c5e347ab2306db4"
          },
          "object": {
            "bytes": 799464,
            "git_blob": "7e884e1b23f1440f1d3b0db34773c99640fefa6f",
            "sha256": "a8d47dbe502208d88d238a0a135f53d38340c143b0b2ef04781ac4cfcfd957d7"
          },
          "driver": {
            "git_blob": "62dc05489af977ca20ebc46eb8dd8e8e0845c3bb",
            "bytes": 1409,
            "sha256": "4f3b3bd2de3b181de1a4577d8f55a02547f603c81a0ef0b2e7a4272cc9c51df8"
          },
          "required_public_types": 1,
          "ordered_audits": [
            "P196.OriginalMotifScalarNonresetAnchor.scalar_single_stock_nonreset_anchor"
          ],
          "source_receipt": {
            "git_blob": "4b36bb8c69d5d26bded1b20f4beb0d3655ffea28",
            "bytes": 1397,
            "sha256": "92e36cdd0f50f5adaff3cc55a9ed75918374ebdd632f094b0020e48416dc7e34"
          },
          "type_receipt": {
            "git_blob": "2f0c06afa5b1c4f8e5cfd6381943d77c67ab2d63",
            "bytes": 1285,
            "sha256": "646a5416ec9abd5a09ba67487d9fa96c1d94219bf3b2a7648633b6a5ddb0e695"
          },
          "qualified_receipt": {
            "git_blob": "f9b4f6a584c25362ffa2e5c62ac9c14b8ecb5894",
            "bytes": 3298,
            "sha256": "b4768383e441528ea80157de096070cd6ff42fa2fb5ee7a2741ea37c58192278"
          },
          "printed_source_axioms": [
            {
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ],
              "declaration": "P196.OriginalMotifScalarNonresetAnchor.scalar_single_stock_nonreset_anchor"
            }
          ],
          "original_run": {
            "run_id": 53265041620,
            "job_id": 164952460534,
            "head": "6a0a014ce25c0f13b89bcfec6028ac997f1277c1",
            "stage": "0cbef239c02adc97514cf8df9af3b3e014baa50b",
            "attempt": 1,
            "run_number": 1
          },
          "disposition": {
            "index": 1,
            "module": "P196.OriginalMotifScalarNonresetAnchor",
            "source": {
              "git_blob": "a0a9b2125dd89e8891420cf595988be8e808435e",
              "bytes": 18037,
              "sha256": "1c77cd6ca353a6bc10cd1fcddb950fc86a6ba3a73faabbe89c5e347ab2306db4"
            },
            "status": "SOURCE_PASS_TYPE_REJECTED",
            "consumed": true,
            "held_object": {
              "bytes": 799464,
              "git_blob": "7e884e1b23f1440f1d3b0db34773c99640fefa6f",
              "sha256": "a8d47dbe502208d88d238a0a135f53d38340c143b0b2ef04781ac4cfcfd957d7"
            },
            "admitted": false
          },
          "admitted": false,
          "source_consumed": true,
          "source_replay_authorized": false,
          "qualification": "Original source PASS; imported type driver failure. Held outside provider authority; separate TYPE-ONLY qualification required."
        }
      ],
      "uninvoked": [
        {
          "index": 4,
          "module": "P196.OriginalMotifScalarMinimumStockNormalization",
          "source": {
            "git_blob": "c42b2f322a6b47a73f9028a6fdeda02dacfcb5c4",
            "bytes": 25679,
            "sha256": "7f83ebcb1f0ba2572c8dda9cfc6eb3bf24e5bc8b518a5191d9bd096e2e8614d2"
          },
          "status": "EXPLICIT_UNINVOKED",
          "consumed": false
        },
        {
          "index": 10,
          "module": "P196.OriginalMotifScalarProductiveEscape",
          "source": {
            "git_blob": "ad3ddb396a5e66321661a19507e3e1f2e76f1d32",
            "bytes": 3934,
            "sha256": "5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3"
          },
          "status": "EXPLICIT_UNINVOKED",
          "consumed": false
        },
        {
          "index": 11,
          "module": "P196.OriginalMotifScalarAliasTerminalExit",
          "source": {
            "git_blob": "c3f3610e1285a93c44b0d327641fd67f1f64b13c",
            "bytes": 4314,
            "sha256": "9af97504f8b7e0ae753501763fbba17d6b30e16f8e4b19a88c00cdf1d37e11a0"
          },
          "status": "EXPLICIT_UNINVOKED",
          "consumed": false
        }
      ],
      "execution": {
        "publisher": 1,
        "native": 1,
        "source": 9,
        "imported_type": 7,
        "original_job_log": 1,
        "observer_invocations": 1,
        "observer_completions": 1,
        "valid_observations": 1,
        "data_adopter": 1
      },
      "closed_routes": "Native38 original publisher/native/source/type/original-log/observer/adopter entries are closed. Exact immutable bytes remain readable. Both held original source objects require a separate corrected TYPE-ONLY qualification; their source replay is forbidden. Only fresh corrected or explicitly uninvoked sources may enter a fresh source batch.",
      "original196": "OPEN",
      "unrestricted_all_N_DFA": "OPEN",
      "qualification": "Five exact original source+full-type PASS candidates are admitted. First198 complete provider rows, their scopes, and prior1137 consumption remain literal. Source-PASS/type-failed objects remain unadmitted, independently from source failures and explicit uninvoked entries."
    },
    "union_ratification": {
      "schema": "P196_HELD_NATIVE38_TYPE1_ROOT_RATIFICATION_V1",
      "status": "ROOT_RATIFIED_ACTUAL205_CURRENT1146",
      "source": {
        "git_blob": "7f777539972c74570fa629d31f3dda73e02772ec",
        "bytes": 35279,
        "sha256": "c7aaeea3b00ffa55736cf89beacbfdd8bea3d56266c4ee1ee8bd268728061315"
      },
      "peer": {
        "git_blob": "c4e86498541b4d8793fc246cf26c581e505d28ff",
        "bytes": 3041,
        "sha256": "fb10d8b5d595f98be4d5927a07a5ca3acd974f861b1aef427b5319f76ca8de87"
      },
      "adoption": {
        "git_blob": "37c3df9a24fc0458a585657f88404e9e1859115b",
        "bytes": 166837,
        "sha256": "3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe"
      },
      "providers": {
        "git_blob": "f32a4bcb3fe4a89da63acf9a2549e3c75b73025e",
        "bytes": 1006054,
        "sha256": "a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1"
      },
      "current": {
        "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
        "bytes": 61108,
        "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
      },
      "entry": {
        "git_blob": "80ff31268e2ef613e0febb0f227fb531bfa7d0c8",
        "bytes": 1141,
        "sha256": "b1e6d87cebf50fff8a499a09c2d6448eb2ac4ebce2d2581874a4e9e28c47817c"
      },
      "result": {
        "git_blob": "5e0eb848b38544fd5e2799c90e97e59217acfc0f",
        "bytes": 1330762,
        "sha256": "62ccaf9259656a49d9564dadc9cc95b5da69712a182486a34cb263fae9d272de"
      },
      "receipt": {
        "git_blob": "fb052d169b5765891a0f200b3810a2e3ee8c8b2c",
        "bytes": 1949,
        "sha256": "01388839db62b684b6392d72fbbcac75ae75499ab55e4b432675a53480b11a2e"
      },
      "postcheck": {
        "git_blob": "861d82abec98a2638b9899e699b6dd66bd32546a",
        "bytes": 2575,
        "sha256": "efbd41415b5aacfd9dd12dcac5b4f14fee376bc34c5b3bd5c30b4814ae34528f"
      },
      "provider_count": 205,
      "source_exclusion_count": 1146,
      "total_object_bytes": 116076432,
      "original196": "OPEN",
      "unrestricted_all_N_DFA": "OPEN",
      "qualification": "Two previously held original source objects now have separate complete corrected type proofs and original custody; original203 rows and current1146 raw bytes remain unchanged. Pending Native39 results are not yet adopted.",
      "execution": {
        "adopter": 1,
        "observer_replay": 0,
        "source_replay": 0,
        "type_replay": 0,
        "provider_recompile": 0,
        "original_endpoint_requests": 0
      },
      "findings": []
    },
    "union_receipt": {
      "schema": "P196_ROOT_HELD_NATIVE38_TYPE1_ADOPTER_RECEIPT_V1",
      "status": "ONE_DATA_ONLY_ADOPTER_CALL_COMPLETED",
      "source": {
        "git_blob": "7f777539972c74570fa629d31f3dda73e02772ec",
        "bytes": 35279,
        "sha256": "c7aaeea3b00ffa55736cf89beacbfdd8bea3d56266c4ee1ee8bd268728061315"
      },
      "peer": {
        "git_blob": "c4e86498541b4d8793fc246cf26c581e505d28ff",
        "bytes": 3041,
        "sha256": "fb10d8b5d595f98be4d5927a07a5ca3acd974f861b1aef427b5319f76ca8de87"
      },
      "entry": {
        "git_blob": "80ff31268e2ef613e0febb0f227fb531bfa7d0c8",
        "bytes": 1141,
        "sha256": "b1e6d87cebf50fff8a499a09c2d6448eb2ac4ebce2d2581874a4e9e28c47817c"
      },
      "input_map": {
        "git_blob": "01345a2ff78d090fbec8875cb6a507cd873f762e",
        "bytes": 7908,
        "sha256": "10abd0dcb2fc542bf2a58fccd47c63c316d1fa4d77e7970ad72b7f85cfab8fba"
      },
      "result": {
        "git_blob": "5e0eb848b38544fd5e2799c90e97e59217acfc0f",
        "bytes": 1330762,
        "sha256": "62ccaf9259656a49d9564dadc9cc95b5da69712a182486a34cb263fae9d272de"
      },
      "postcheck": {
        "git_blob": "861d82abec98a2638b9899e699b6dd66bd32546a",
        "bytes": 2575,
        "sha256": "efbd41415b5aacfd9dd12dcac5b4f14fee376bc34c5b3bd5c30b4814ae34528f"
      },
      "documents": {
        "adoption": {
          "git_blob": "37c3df9a24fc0458a585657f88404e9e1859115b",
          "bytes": 166837,
          "sha256": "3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe"
        },
        "current": {
          "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
          "bytes": 61108,
          "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
        },
        "providers": {
          "git_blob": "f32a4bcb3fe4a89da63acf9a2549e3c75b73025e",
          "bytes": 1006054,
          "sha256": "a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1"
        }
      },
      "adopter_invocations": 1,
      "observer_invocations": 0,
      "native_source_type_invocations": 0,
      "original_endpoint_requests": 0,
      "findings": []
    },
    "union_entry": {
      "schema": "P196_ROOT_HELD_NATIVE38_TYPE1_ADOPTER_ENTRY_V1",
      "source": {
        "git_blob": "7f777539972c74570fa629d31f3dda73e02772ec",
        "bytes": 35279,
        "sha256": "c7aaeea3b00ffa55736cf89beacbfdd8bea3d56266c4ee1ee8bd268728061315"
      },
      "peer": {
        "git_blob": "c4e86498541b4d8793fc246cf26c581e505d28ff",
        "bytes": 3041,
        "sha256": "fb10d8b5d595f98be4d5927a07a5ca3acd974f861b1aef427b5319f76ca8de87"
      },
      "input_map": {
        "git_blob": "01345a2ff78d090fbec8875cb6a507cd873f762e",
        "bytes": 7908,
        "sha256": "10abd0dcb2fc542bf2a58fccd47c63c316d1fa4d77e7970ad72b7f85cfab8fba"
      },
      "interface": {
        "git_blob": "7d819c6a71d3a13884d410b396cdef17f8ef06d4",
        "bytes": 3870,
        "sha256": "814491b5d50ccb2c05267b3db6b18217a3d5bf7cd454048a8fb50e70e89cc81c"
      },
      "actual_observation": {
        "git_blob": "8a229f788b1fb438ae1ad371a37348a12835bc71",
        "bytes": 89755,
        "sha256": "f1c9c2e636e9ae9be61acd4e4d558adaa9628215502af0bd66295745c0d1cd78"
      },
      "entry": "buildHeldNative38Type1Adoption(input)",
      "data_calls_authorized": 1,
      "automatic_retry": false,
      "native_calls": 0,
      "original_endpoint_calls": 0
    },
    "union_peer": {
      "schema": "P196_ROOT_HELD_NATIVE38_TYPE1_ADOPTER_PEER_V1",
      "status": "CLOSED_DATA_ONLY_HELD_TYPE_ADOPTER_READY",
      "source": {
        "git_blob": "7f777539972c74570fa629d31f3dda73e02772ec",
        "bytes": 35279,
        "sha256": "c7aaeea3b00ffa55736cf89beacbfdd8bea3d56266c4ee1ee8bd268728061315"
      },
      "interface": {
        "git_blob": "7d819c6a71d3a13884d410b396cdef17f8ef06d4",
        "bytes": 3870,
        "sha256": "814491b5d50ccb2c05267b3db6b18217a3d5bf7cd454048a8fb50e70e89cc81c"
      },
      "input_map": {
        "git_blob": "01345a2ff78d090fbec8875cb6a507cd873f762e",
        "bytes": 7908,
        "sha256": "10abd0dcb2fc542bf2a58fccd47c63c316d1fa4d77e7970ad72b7f85cfab8fba"
      },
      "static_checker": {
        "git_blob": "0794c57686beaff77fe898862c02978f44109afa",
        "bytes": 6692,
        "sha256": "08c2dea0cb8f78060a4cae81f1f70bd16578b86df2ceaf8b5bb8580f13f61866"
      },
      "static_inputs": {
        "git_blob": "4f0f82193c2b64ebef506c4ab6ee4253af7792ec",
        "bytes": 2245,
        "sha256": "d76e71490e72ad5f8706c20981b9e0a4ba3d460eca825ccc97cbca3036f88500"
      },
      "static_result": {
        "git_blob": "cec133742b7bb282b8a11bd91f8e17fd0ad077f4",
        "bytes": 70113,
        "sha256": "74f1107b63cd0c6ccf3365ee8e4dbaa5bf7827505b2c87ac3eaea0a8a1e99fc0"
      },
      "static_comparisons": 700,
      "root_binding_checks": [
        {
          "name": "root.actual.observation",
          "pass": true
        },
        {
          "name": "root.actual.observer_entry",
          "pass": true
        },
        {
          "name": "root.actual.observer_receipt",
          "pass": true
        },
        {
          "name": "root.actual.observer_peer",
          "pass": true
        },
        {
          "name": "root.actual.observer_source",
          "pass": true
        },
        {
          "name": "root.actual.observer_plan",
          "pass": true
        },
        {
          "name": "root.actual.observer_input",
          "pass": true
        },
        {
          "name": "root.actual.member_readback",
          "pass": true
        },
        {
          "name": "root.actual.custody",
          "pass": true
        },
        {
          "name": "root.prior.prior_providers",
          "pass": true
        },
        {
          "name": "root.prior.prior_consumption",
          "pass": true
        },
        {
          "name": "root.prior.prior_adoption",
          "pass": true
        },
        {
          "name": "root.prior.prior_ratification",
          "pass": true
        },
        {
          "name": "root.actual_candidate_sources",
          "pass": true
        },
        {
          "name": "root.actual_candidate_objects",
          "pass": true
        },
        {
          "name": "root.complete_observation",
          "pass": true
        },
        {
          "name": "root.exact_author_static",
          "pass": true
        },
        {
          "name": "root.unique205",
          "pass": true
        }
      ],
      "comparison_count": 718,
      "findings": [],
      "scope": "Independent exact binding to Root's already completed original custody and once-only observer, plus literal review of the pure append-only document builder. Original failed types and separate corrected contracts are retained; current1146 is returned byte-for-byte. This review generates no adoption outputs.",
      "actual_adopter_invocations": 0
    },
    "union_postcheck": {
      "schema": "P196_ROOT_HELD_NATIVE38_TYPE1_ADOPTION_POSTCHECK_V1",
      "status": "EXACT_COMPLETE_OUTPUTS_VERIFIED",
      "source": {
        "git_blob": "7f777539972c74570fa629d31f3dda73e02772ec",
        "bytes": 35279,
        "sha256": "c7aaeea3b00ffa55736cf89beacbfdd8bea3d56266c4ee1ee8bd268728061315"
      },
      "entry": {
        "git_blob": "80ff31268e2ef613e0febb0f227fb531bfa7d0c8",
        "bytes": 1141,
        "sha256": "b1e6d87cebf50fff8a499a09c2d6448eb2ac4ebce2d2581874a4e9e28c47817c"
      },
      "result": {
        "git_blob": "5e0eb848b38544fd5e2799c90e97e59217acfc0f",
        "bytes": 1330762,
        "sha256": "62ccaf9259656a49d9564dadc9cc95b5da69712a182486a34cb263fae9d272de"
      },
      "documents": {
        "adoption": {
          "git_blob": "37c3df9a24fc0458a585657f88404e9e1859115b",
          "bytes": 166837,
          "sha256": "3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe"
        },
        "current": {
          "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
          "bytes": 61108,
          "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
        },
        "providers": {
          "git_blob": "f32a4bcb3fe4a89da63acf9a2549e3c75b73025e",
          "bytes": 1006054,
          "sha256": "a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1"
        }
      },
      "comparison_count": 18,
      "checks": [
        {
          "name": "whole output adoption",
          "pass": true
        },
        {
          "name": "whole output current",
          "pass": true
        },
        {
          "name": "whole output providers",
          "pass": true
        },
        {
          "name": "exact203 prefix",
          "pass": true
        },
        {
          "name": "exact2 observed candidates",
          "pass": true
        },
        {
          "name": "literal current1146",
          "pass": true
        },
        {
          "name": "205 unique providers",
          "pass": true
        },
        {
          "name": "116076432 object bytes",
          "pass": true
        },
        {
          "name": "no source consumption",
          "pass": true
        },
        {
          "name": "two full imported types",
          "pass": true
        },
        {
          "name": "adoption provider link",
          "pass": true
        },
        {
          "name": "complete partition",
          "pass": true
        },
        {
          "name": "retain failed types",
          "pass": true
        },
        {
          "name": "separate original origins",
          "pass": true
        },
        {
          "name": "actual custody",
          "pass": true
        },
        {
          "name": "one completed call",
          "pass": true
        },
        {
          "name": "no external execution",
          "pass": true
        },
        {
          "name": "open goals",
          "pass": true
        }
      ],
      "findings": []
    },
    "observer_receipt": {
      "schema": "P196_ROOT_NATIVE39_OBSERVER_RECEIPT_V1",
      "status": "ACTUAL_BOUND_OBSERVER_COMPLETED_ONCE",
      "entry": {
        "git_blob": "4783e75d8d7aed43c53402ed29ce18c79a5ef55d",
        "bytes": 1263,
        "sha256": "cdedad6e93554962e8798154141ae087098ec2470e715517be1c23e08c4513cf"
      },
      "result": {
        "git_blob": "f713c86235ea3ad0f1d38f6972f5d5f16be52e1f",
        "bytes": 96648,
        "sha256": "d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0"
      },
      "source": {
        "git_blob": "da5406d8d01667516999b6206360305a39d0705d",
        "bytes": 30536,
        "sha256": "433d636cbbbff78b4ff1b2f03dcd6d6fac7def924df8a3e0fad86e60db1c703e"
      },
      "plan": {
        "git_blob": "0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6",
        "bytes": 705842,
        "sha256": "18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef"
      },
      "input": {
        "git_blob": "cb3d2683d7c24d59dd193eea2506b8746b8d4958",
        "bytes": 42462,
        "sha256": "d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6"
      },
      "root_peer": {
        "git_blob": "c7e5c002e92a328267a1ab187f24b053605f2ae2",
        "bytes": 2783,
        "sha256": "2bd8572742676303e7f5965ac12a2d43d088958f063a10b4a5675650c1ec8882"
      },
      "origin": {
        "run": 53275728977,
        "job": 164986580658,
        "head": "4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8"
      },
      "result_status": "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",
      "comparisons": 916,
      "findings": [],
      "all_current_members_read": true,
      "current_member_count": 71,
      "source_dispositions": [
        {
          "index": 0,
          "module": "P196.OriginalMotifScalarCoreProjection",
          "source": {
            "git_blob": "1980aab518f6f74286ed62c28317d2109f8e4f23",
            "bytes": 12979,
            "sha256": "8af67b9d355c33da345f2a44d0b9061f4aaab6b6220725b5a97b8b47794d5fe3"
          },
          "status": "SOURCE_REJECTED",
          "consumed": true,
          "admitted": false
        },
        {
          "index": 1,
          "module": "P196.OriginalMotifScalarAliasLanguage",
          "source": {
            "git_blob": "f5475936c1a91b7ed22612a3f5c728dd27379cac",
            "bytes": 18827,
            "sha256": "9fc06edfdd8a5274730194611dbfafa0adec159d4e6b86df9826cc797602bb8f"
          },
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "index": 2,
          "module": "P196.OriginalMotifScalarAliasPrefix",
          "source": {
            "git_blob": "0dc9de78cabaa1d044b4b17d20ffb601058761ac",
            "bytes": 13937,
            "sha256": "8ef7c5799163f547dc7a438cbb35fb8fd5c768b657fe3333c7d2fcf8b2f9a510"
          },
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "index": 3,
          "module": "P196.OriginalMotifScalarProductiveEscape",
          "source": {
            "git_blob": "ad3ddb396a5e66321661a19507e3e1f2e76f1d32",
            "bytes": 3934,
            "sha256": "5cdd2c556419391a6e32dc1498ce48ae0f12ff8ba7c447f8f4e42e8ce2fb8da3"
          },
          "status": "SOURCE_REJECTED",
          "consumed": true,
          "admitted": false
        },
        {
          "index": 4,
          "module": "P196.OriginalMotifScalarAliasTerminalExit",
          "source": {
            "git_blob": "c3f3610e1285a93c44b0d327641fd67f1f64b13c",
            "bytes": 4314,
            "sha256": "9af97504f8b7e0ae753501763fbba17d6b30e16f8e4b19a88c00cdf1d37e11a0"
          },
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "index": 5,
          "module": "P196.OriginalMotifScalarSuffixCycleCountermodel",
          "source": {
            "git_blob": "eba2bde75aa7c0fb54a0880dfc63a92917bd9aec",
            "bytes": 13069,
            "sha256": "9529e32d640d8443e845252a8247014daa44ae7a32759239e56fcb3a87b9fcc9"
          },
          "status": "SOURCE_REJECTED",
          "consumed": true,
          "admitted": false
        }
      ],
      "admitted_source_count": 3,
      "admitted_full_types": 5,
      "admitted_ordered_audits": 5,
      "actual_observer_invocations": 1,
      "actual_native_or_provider_execution_by_observer": 0,
      "old_original_endpoint_requests": 0,
      "automatic_retry_allowed": false,
      "qualification": "Three actual source/type passes are admission candidates; all six original source identities are consumed. Authority union and current-ledger successor remain separate."
    },
    "observer_entry": {
      "schema": "P196_ROOT_NATIVE39_OBSERVER_ENTRY_V1",
      "status": "ENTERING_EXACT_BOUND_OBSERVER_ONCE",
      "source": {
        "git_blob": "da5406d8d01667516999b6206360305a39d0705d",
        "bytes": 30536,
        "sha256": "433d636cbbbff78b4ff1b2f03dcd6d6fac7def924df8a3e0fad86e60db1c703e"
      },
      "plan": {
        "git_blob": "0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6",
        "bytes": 705842,
        "sha256": "18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef"
      },
      "input": {
        "git_blob": "cb3d2683d7c24d59dd193eea2506b8746b8d4958",
        "bytes": 42462,
        "sha256": "d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6"
      },
      "root_peer": {
        "git_blob": "c7e5c002e92a328267a1ab187f24b053605f2ae2",
        "bytes": 2783,
        "sha256": "2bd8572742676303e7f5965ac12a2d43d088958f063a10b4a5675650c1ec8882"
      },
      "origin": {
        "run": 53275728977,
        "job": 164986580658,
        "head": "4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8"
      },
      "member_count": 71,
      "member_bytes": 4023693,
      "member_source": "Whole cached bytes of exact original members physically preserved at CP783; no original endpoint access.",
      "invocation_number": 1,
      "automatic_retry_allowed": false,
      "native_source_compiler_invocations": 0,
      "type_compiler_invocations": 0
    },
    "observer_peer": {
      "schema": "P196_ROOT_NATIVE39_BOUND_OBSERVER_PEER_V1",
      "status": "CLOSED_BOUND_OBSERVER_CURRENT_EVIDENCE_REVIEW",
      "subject": {
        "source": {
          "git_blob": "da5406d8d01667516999b6206360305a39d0705d",
          "bytes": 30536,
          "sha256": "433d636cbbbff78b4ff1b2f03dcd6d6fac7def924df8a3e0fad86e60db1c703e"
        },
        "plan": {
          "git_blob": "0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6",
          "bytes": 705842,
          "sha256": "18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef"
        },
        "input": {
          "git_blob": "cb3d2683d7c24d59dd193eea2506b8746b8d4958",
          "bytes": 42462,
          "sha256": "d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6"
        }
      },
      "static_checker": {
        "git_blob": "10763150a340c216eddee3f653c76450431a2ab4",
        "bytes": 13223,
        "sha256": "5eb7aaf0636c9952858ee7a97410d29d7ddce342d302f915c862f8136e960ced"
      },
      "static_input_map": {
        "git_blob": "c1982b1dfd69f34e5f7b7cc42b354299e7e54850",
        "bytes": 7089,
        "sha256": "20de33f62e47c316061a19eee2a644382093005e21b42a634ab1155f787df39f"
      },
      "exact_reproduced_checks": {
        "git_blob": "8c48a8438228aee4abc70e5c047a205e52ca7ebd",
        "bytes": 45210,
        "sha256": "cc4c90aa78e5d14a505069a43d95a8b46feee90adf5e49eec81183080b56f9d4"
      },
      "static_comparisons": 473,
      "root_checks": [
        {
          "name": "root_whole473_reproduction",
          "ok": true
        },
        {
          "name": "root_actual_custody_pin",
          "ok": true
        },
        {
          "name": "root_original_run_identity",
          "ok": true
        },
        {
          "name": "root_original_result_pin",
          "ok": true
        },
        {
          "name": "root_all71_physical_members",
          "ok": true
        }
      ],
      "source_inverse": {
        "git_blob": "0bbc5b356d69becbef874f36d44636f1e2584613",
        "bytes": 65918,
        "sha256": "e0a76e0ec390d3d59ef8658151330e185e642455450f2f303860cbdd2fe67f33"
      },
      "plan_inverse": {
        "git_blob": "b900354a6577cba9272a952298a300942c2efa9f",
        "bytes": 1512705,
        "sha256": "828d4b0f61e9be24287f6346b7ce6b85fb89b9f36289c86a7d45d34a16b3a2fa"
      },
      "actual_custody": {
        "git_blob": "2e8955e7566e3c52d4103b524b9805469c33951d",
        "bytes": 3328,
        "sha256": "3f3f5b74a94901e5de1fddd44f13ecff5f330b066a4958b780e8d9386ae854ee"
      },
      "whole_member_readback": {
        "git_blob": "a5f4b3b40ecf8b0635e22d54f3264ce3543620d0",
        "bytes": 21077,
        "sha256": "0f8da4d392381dca070339edcf803e1c5b274ede3db9947f3bbb79413367eb11"
      },
      "physical_checkpoint": "bc9f769940675fea88691903ad510fb8ad4da4dd",
      "member_count": 71,
      "member_bytes": 4023693,
      "pre_entry_all_members_rehydrated": true,
      "comparison_count": 478,
      "findings": [],
      "execution": {
        "observer": 0,
        "source_compiler": 0,
        "type_compiler": 0,
        "original_endpoint": 0
      }
    },
    "current_release": {
      "schema": "P196_ROOT_FINITE196_NATIVE39_RELEASE_V1",
      "status": "ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH",
      "controller": {
        "git_blob": "ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df",
        "bytes": 804086,
        "sha256": "afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe"
      },
      "manifest": {
        "git_blob": "83c9073f215236cd82bf77551be30ace8cae495d",
        "bytes": 205934,
        "sha256": "2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22"
      },
      "workflow": {
        "git_blob": "9080baccddf9855e9680f8fd548ae0f69779bbf4",
        "bytes": 3114,
        "sha256": "15b8caa135352cb52b64970cc7bb5375ec27e0948bf590699dfb9af44770ff85"
      },
      "peer": {
        "git_blob": "d09f26b44c4693f7416c8308f7d1dc475b7e0b4a",
        "bytes": 2914,
        "sha256": "1731e1ee3c006a24346a7fb45a30d7921d28a03db7eff4b8252f8a9a547adca4"
      },
      "complete_data_validation": {
        "git_blob": "3cdf2bdab136e3a369ff3442efa53cb2b72d0d21",
        "bytes": 4841,
        "sha256": "e7d0402914ff2810339a8de37b525a91d8642e80fa8d08f2792cdc1fc0980231"
      },
      "source_count": 6,
      "full_public_types": 11,
      "ordered_axiom_audits": 11,
      "prior_provider_compilations": 0,
      "automatic_retry_allowed": false,
      "original196": "OPEN",
      "unrestricted_all_N_DFA": "OPEN"
    },
    "current_control_peer": {
      "schema": "P196_ROOT_FINITE196_NATIVE39_CONTROL_PEER_V1",
      "status": "CLOSED_COMPACT_FINITE196_NATIVE39_CONTROL",
      "subject": {
        "controller": {
          "git_blob": "ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df",
          "bytes": 804086,
          "sha256": "afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe"
        },
        "manifest": {
          "git_blob": "83c9073f215236cd82bf77551be30ace8cae495d",
          "bytes": 205934,
          "sha256": "2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22"
        },
        "workflow": {
          "git_blob": "9080baccddf9855e9680f8fd548ae0f69779bbf4",
          "bytes": 3114,
          "sha256": "15b8caa135352cb52b64970cc7bb5375ec27e0948bf590699dfb9af44770ff85"
        },
        "publisher": {
          "git_blob": "fc22743f1fd773ec684749f8615f36a8f3855f60",
          "bytes": 5163,
          "sha256": "12ed87a5618b4e3387ccec3b5501866f560193caa30c8dc991ee84499ff3fdd9"
        }
      },
      "static_checker": {
        "git_blob": "1701b0cd92b8ee4793e151ae99a7de907d2ff166",
        "bytes": 16502,
        "sha256": "63cba71124d88b9570bf71a0c51720edd2c41b2f81bb7b2083095be0b680cf81"
      },
      "static_inputs": {
        "git_blob": "b79e9d7a63d0c964034b9d74e9a44f1f0f875002",
        "bytes": 28153,
        "sha256": "0d44e9c762992c22c7f3b4281766a3196b7d0dc0746dcf5cfb22c49ac8e397d0"
      },
      "static_result": {
        "git_blob": "b6e20a2341c966250bedae4d5a0f42c718982e68",
        "bytes": 313510,
        "sha256": "7c6d5540fdbd7a996f241bed75c8935988a46c349793182bfab079121f5e824b"
      },
      "static_comparisons": 3752,
      "exact_author_bytes": true,
      "actual_python_gate": {
        "git_blob": "3cdf2bdab136e3a369ff3442efa53cb2b72d0d21",
        "bytes": 4841,
        "sha256": "e7d0402914ff2810339a8de37b525a91d8642e80fa8d08f2792cdc1fc0980231"
      },
      "actual_gate_comparisons": 23,
      "comparison_count": 3775,
      "authority": {
        "providers": 203,
        "source_exclusions": 1146,
        "copied_object_bytes": 113548136
      },
      "fixed_counts": {
        "copied_providers": 203,
        "copied_object_bytes": 113548136,
        "new_sources": 6,
        "source_bytes": 67060,
        "drivers": 6,
        "driver_bytes": 9904,
        "public_types": 11,
        "ordered_audits": 11
      },
      "mathematical_scope": "Six fixed source identities with full independent types and ordered axiom audits. Existing qualified objects are copied without recompilation; no claimed original196 or unrestricted all-N proof.",
      "whole_control_inverse": {
        "git_blob": "33ed9cc3288e13687ecea3079bac4786361cdb7d",
        "bytes": 292320,
        "sha256": "f03f92d0adf307bc3b95c2d25787ef8a659dab85fcd78256b45ab7d4d7c488eb"
      },
      "findings": [],
      "execution": {
        "data_only_gate": 1,
        "native": 0,
        "source": 0,
        "type": 0,
        "provider_recompile": 0
      },
      "qualification": "Root reproduced the pure static control checks exactly and independently bound the one actual data-only outcome to the frozen controller/manifest. Native compiler invocation is a separate next action."
    },
    "current_publication_receipt": {
      "schema": "P196_ROOT_NATIVE39_ACTIVATION_PUBLISHER_RECEIPT_V1",
      "status": "ACTIVATION_PUBLISHED_AND_ORIGINAL_RUN_OBSERVED",
      "entry": {
        "git_blob": "a4e08d2d919bd7d794332299bf36de8de47d540d",
        "bytes": 1573,
        "sha256": "d5889cb6f4f308443cda84e162aac7dbb2384cfd9b3be178f025c1a352f279ab"
      },
      "publisher": {
        "git_blob": "fc22743f1fd773ec684749f8615f36a8f3855f60",
        "bytes": 5163,
        "sha256": "12ed87a5618b4e3387ccec3b5501866f560193caa30c8dc991ee84499ff3fdd9"
      },
      "result": {
        "git_blob": "838fa33767d18dd9562d894101f8bbf7601b5710",
        "bytes": 349,
        "sha256": "d0294d27c2963ead727e666c349bb55599bfe9cb8f1f18437c0c293ebaa91123"
      },
      "activation": {
        "git_blob": "1907bf18f6eb847d3addbb17e2f6c15d58638bd6",
        "bytes": 1247,
        "sha256": "d9fb63568129cc3ec53b78dbd16524184380347116deb885b2782780c1ac3535"
      },
      "stage": "5a0db073201d50167fff39c5c594681846f4e4ac",
      "head": "4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8",
      "run_id": 53275728977,
      "job_id": 164986580658,
      "successful_ref_updates": 1,
      "native_invocations": 1,
      "automatic_retry": false
    },
    "current_publication_entry": {
      "schema": "P196_ROOT_NATIVE39_ACTIVATION_PUBLISHER_ENTRY_V1",
      "publisher": {
        "git_blob": "fc22743f1fd773ec684749f8615f36a8f3855f60",
        "bytes": 5163,
        "sha256": "12ed87a5618b4e3387ccec3b5501866f560193caa30c8dc991ee84499ff3fdd9"
      },
      "controller": {
        "git_blob": "ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df",
        "bytes": 804086,
        "sha256": "afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe"
      },
      "manifest": {
        "git_blob": "83c9073f215236cd82bf77551be30ace8cae495d",
        "bytes": 205934,
        "sha256": "2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22"
      },
      "peer": {
        "git_blob": "d09f26b44c4693f7416c8308f7d1dc475b7e0b4a",
        "bytes": 2914,
        "sha256": "1731e1ee3c006a24346a7fb45a30d7921d28a03db7eff4b8252f8a9a547adca4"
      },
      "release": {
        "git_blob": "47ef970a5ce1ce401e6c479f117b624edac7f716",
        "bytes": 1253,
        "sha256": "1972a78a54c9f7cfe18b3ef04425ab750e63ec559ad63389743da20c1f189a06"
      },
      "complete_data_gate": {
        "git_blob": "3cdf2bdab136e3a369ff3442efa53cb2b72d0d21",
        "bytes": 4841,
        "sha256": "e7d0402914ff2810339a8de37b525a91d8642e80fa8d08f2792cdc1fc0980231"
      },
      "stage_commit": "5a0db073201d50167fff39c5c594681846f4e4ac",
      "stage_readback": {
        "git_blob": "9cbbfadd7d7524210b7f7158679d05c9f98e14fc",
        "bytes": 15007,
        "sha256": "08b68e35439e8427af429a6a984ac52fa5762515712718127d6f04c23dcff118"
      },
      "scope": "One root-owned nonforce activation publication. No prior source identity or original endpoint is re-entered.",
      "automatic_native_retry": false
    },
    "complete_validation_receipt": {
      "schema": "P196_ROOT_NATIVE39_COMPLETE_DATA_GATE_RECEIPT_V1",
      "status": "COMPLETE_EXACT_DATA_VALIDATION_PASSED_CLOSED",
      "origin": {
        "run_id": 53275321598,
        "head": "3d1b16313f83e315cf95c9efbfbf340959b50673",
        "attempt": 1,
        "run_number": 1
      },
      "job_id": 164985320498,
      "source": {
        "git_blob": "7f95d310cd158f7b22ca43396bb70e9f56bef589",
        "bytes": 22305,
        "sha256": "1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"
      },
      "input": {
        "git_blob": "e6b86141aefce432ac69f8a7b5de55c1cb243772",
        "bytes": 120642,
        "sha256": "f8c35745fa01a0926600e4017b2b3ed91ccc81b1c6621ecbf86c77780d2de5be"
      },
      "workflow": {
        "git_blob": "8cf3d1d60392118f7511cc2fb4893d957ed5fcae",
        "bytes": 7220,
        "sha256": "e5271b020cd021bc1660ee0cf6eb12c96e13773a8429e344ea2db447fc9bc115"
      },
      "controller": {
        "git_blob": "ccc994a7e17415c68ddb8bd3ab3f0c9517aa95df",
        "bytes": 804086,
        "sha256": "afa6ad6b87b6ac3e287bc3e8924a0425d41458faa4f44123872c41a6b9a3ecbe"
      },
      "manifest": {
        "git_blob": "83c9073f215236cd82bf77551be30ace8cae495d",
        "bytes": 205934,
        "sha256": "2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22"
      },
      "activation": {
        "git_blob": "da7efc0a825e74223fa3e76122089496e4591be3",
        "bytes": 1559,
        "sha256": "9c550fbf956955677c3d4a2701a308510321a3201fd48e587dd9f3ffc49e518a"
      },
      "run": {
        "git_blob": "392147511b69ce88051b37fbca2e313c6df6392f",
        "bytes": 12509,
        "sha256": "61e4cf9de9da0f0bf1d7737cc1f8e1659d3b6d8b7c1329116db9c2095977d0b4"
      },
      "jobs": {
        "git_blob": "f5b52bacd2f5aaf6a5066c5211cb167406b95759",
        "bytes": 728,
        "sha256": "b9c6aaaaa73bf286d982052eeca0a9c5a45baad29bbb1c749a3a215e98911c22"
      },
      "original_log_entry": {
        "git_blob": "f8ac4a025c168bdf676c6c1e30029e1f7e340ac9",
        "bytes": 301,
        "sha256": "176e20071f1a65567a712f56957b281860e7c0136aa306c60b153664d1e80363"
      },
      "original_log": {
        "git_blob": "d3a885369de9195dadad8076429da20a24b68117",
        "bytes": 13532,
        "sha256": "c9b0f885753b8608509934bc8d66a8e0fc81cb40a0930d1ca8b577a0a5003be3"
      },
      "envelope": {
        "git_blob": "d297b3d116969640d34aad0b3b4ee629e3daa9ef",
        "bytes": 1585,
        "sha256": "5240d722d069b9c7a8705421c7a4ea8c8acff2ca1a0ccff156a3c2ab7096514c"
      },
      "result": {
        "git_blob": "e62daa221e661cb63961d375f668e2a2dfb79890",
        "bytes": 405257,
        "sha256": "8dd0d82b3eb18d1aa6999a4bb11eb1d9f6a6616b9f82f79c3a907dfa10f2f8cb"
      },
      "stdout": {
        "git_blob": "2de82a1fe8fd74c2cb82397aeec02af617ab215a",
        "bytes": 236,
        "sha256": "34fff32fc88b7cac86b777debcc888d4adf5141fe6ec559ca8b26050b9360b3c"
      },
      "stderr": {
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "comparison_count": 23,
      "checks": [
        {
          "name": "original run completed successfully",
          "pass": true
        },
        {
          "name": "exact original run/head",
          "pass": true
        },
        {
          "name": "single original push attempt",
          "pass": true
        },
        {
          "name": "exact data-only workflow route",
          "pass": true
        },
        {
          "name": "original envelope matches log marker",
          "pass": true
        },
        {
          "name": "exact result pin",
          "pass": true
        },
        {
          "name": "exact checker/input pins",
          "pass": true
        },
        {
          "name": "envelope origin",
          "pass": true
        },
        {
          "name": "successful exact one case",
          "pass": true
        },
        {
          "name": "whole398 documents",
          "pass": true
        },
        {
          "name": "exact whole byte count",
          "pass": true
        },
        {
          "name": "exact controller/manifest",
          "pass": true
        },
        {
          "name": "complete returned outcome",
          "pass": true
        },
        {
          "name": "all367 predicate sites",
          "pass": true
        },
        {
          "name": "2890 actual require calls",
          "pass": true
        },
        {
          "name": "zero cache misses",
          "pass": true
        },
        {
          "name": "same exact output counts",
          "pass": true
        },
        {
          "name": "unchanged1146 source exclusions",
          "pass": true
        },
        {
          "name": "frozen six fully reached",
          "pass": true
        },
        {
          "name": "one checker no subject execution",
          "pass": true
        },
        {
          "name": "no entire module or native/source/type call",
          "pass": true
        },
        {
          "name": "no restore/observer/adopter/original-endpoint calls",
          "pass": true
        },
        {
          "name": "one original log entry",
          "pass": true
        }
      ],
      "require_evaluations": 2890,
      "predicate_sites": 367,
      "unvisited_sites": 0,
      "findings": [],
      "scope": "One complete data-only Python validation; no mathematical Lean source or type was invoked."
    },
    "original_log_entry": {
      "schema": "P196_ROOT_NATIVE39_ORIGINAL_LOG_ENTRY_V1",
      "run_id": 53275728977,
      "job_id": 164986580658,
      "head": "4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8",
      "attempt": 1,
      "run_number": 1,
      "endpoint": "fetch_workflow_job_logs",
      "requests_authorized": 1,
      "automatic_retry": false
    }
  },
  "current_custody_record": {
    "schema": "P196_ROOT_NATIVE39_ORIGINAL_CUSTODY_V1",
    "status": "COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING",
    "origin": {
      "run_id": 53275728977,
      "job_id": 164986580658,
      "head": "4869c4c3c6b6a7ed9fcea3f1ec56b05ae53a88e8",
      "stage": "5a0db073201d50167fff39c5c594681846f4e4ac",
      "attempt": 1,
      "run_number": 1
    },
    "run": {
      "git_blob": "16f5bb076e9ac8276bad5ef1c93fc7bc27d40f76",
      "bytes": 12558,
      "sha256": "921537d04777616bc7af181c1ee5ae73568ee396e5d4103d28f3c220b0e49e07"
    },
    "jobs": {
      "git_blob": "a3242187d92e7e9c63082cc2e87f129576417e1f",
      "bytes": 1081,
      "sha256": "ebbf89330f84ef0fc28e8a45cecf28009891b0e13add6a0d1616b898eb755507"
    },
    "result": {
      "git_blob": "d85ef6859996bf94804b56c9f62213580167f121",
      "bytes": 1109,
      "sha256": "f813d271cba6149537d57c052be60a87b6a28bd54a2428161df04cf3b8b355c9"
    },
    "inventory": {
      "git_blob": "fced16a7efb244c72ae91334ee8efb5ca14b6dd5",
      "bytes": 18444,
      "sha256": "7560d52a5c706a3fc6c954926915e0d5e30b0b4cbdb1c303eb3d87612b1c0a51"
    },
    "batch": {
      "git_blob": "c134e419cf8b370f7cce396026cf3ff79d1b4c8b",
      "bytes": 23641,
      "sha256": "b7622c3b0fadafc704f8254f20e4ac6456ffa1dd2de2613fa16d9defb2b14847"
    },
    "raw_tree": "229e4fa7c46297cb188c4407b1bb2661659cbcdb",
    "member_readback": {
      "git_blob": "a5f4b3b40ecf8b0635e22d54f3264ce3543620d0",
      "bytes": 21077,
      "sha256": "0f8da4d392381dca070339edcf803e1c5b274ede3db9947f3bbb79413367eb11"
    },
    "physical_checkpoint": "bc9f769940675fea88691903ad510fb8ad4da4dd",
    "physical_readback": {
      "git_blob": "52e3edd8b0428524618742ce85817102a5f6e770",
      "bytes": 27465,
      "sha256": "8b36455ec2f852383acdaf2b27b24c17d14273c99db00f66422a6c91cb572b1f"
    },
    "activation_published": {
      "git_blob": "1907bf18f6eb847d3addbb17e2f6c15d58638bd6",
      "bytes": 1247,
      "sha256": "d9fb63568129cc3ec53b78dbd16524184380347116deb885b2782780c1ac3535"
    },
    "activation_saved": {
      "git_blob": "c0918a695a39adfaaafa9b42f3fd81d9fe812ee2",
      "bytes": 1247,
      "sha256": "72e3384508601e0def8254d539057cea305fbda96764b173b2ab4eccadac9743"
    },
    "activation_values_equal": true,
    "log_entry": {
      "git_blob": "40e1d5d53104eb6f9dd1f2c88adff57854677baa",
      "bytes": 296,
      "sha256": "3f99f1c0f486bc3b76e892b964d0f928fcaddb6c8cb76f7bf3ece01c5726f1cd"
    },
    "original_log": {
      "git_blob": "acb0ce78516de25c3744f304b9f3946f4b6fc058",
      "bytes": 26949,
      "sha256": "020dd3eb9677d964b246dcd1abd3ca556c3b4143a786050bfa37c0c87dcec992"
    },
    "original_log_requests": 1,
    "source_compiler_invocations": 6,
    "type_compiler_invocations": 3,
    "prior_provider_compiler_invocations": 0,
    "source_and_type_pass": [
      1,
      2,
      4
    ],
    "source_rejected": [
      0,
      3,
      5
    ],
    "uninvoked": [],
    "current_members": 71,
    "current_bytes": 4023693,
    "full_binary_readback": 6,
    "observer_invocations": 0,
    "adopter_invocations": 0,
    "authority_scope": "Original run copied203 qualified providers. Separate held-type adoption205 is later authority and does not alter this original manifest or result. Three native PASS+type PASS outcomes await distinct observation and adoption; all six entered source identities are consumed.",
    "original196": "OPEN",
    "unrestricted_all_N_DFA": "OPEN",
    "findings": []
  },
  "document_pins": {
    "plan": {
      "git_blob": "0ae45bb6a3c647ed5a9d7f2358a69abdfc6da9e6",
      "bytes": 705842,
      "sha256": "18619761c3ce0ea68282b1d4767e0f17ab21f6d412e59924d52675959c9214ef"
    },
    "prior_providers": {
      "git_blob": "85805ef99f6c52c04b476dd08aebe3edbec3b36a",
      "bytes": 969994,
      "sha256": "52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b"
    },
    "prior_consumption": {
      "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
      "bytes": 61108,
      "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
    },
    "prior_adoption": {
      "git_blob": "40beae33185cf5555ee5dd74b31c00fd40a6952f",
      "bytes": 205090,
      "sha256": "f0ffbf97163b736dfe9a1099c9679912aa2995e68ce7221f1f1af96d0df87045"
    },
    "prior_ratification": {
      "git_blob": "fc1a66577164b5c8c53653af342ec54fffa8b0a5",
      "bytes": 44537,
      "sha256": "2c21a79bda4236b339b7b13c03066bb4fcbffd0a59007966657d8b5bfbe4b6b4"
    },
    "union_providers": {
      "git_blob": "f32a4bcb3fe4a89da63acf9a2549e3c75b73025e",
      "bytes": 1006054,
      "sha256": "a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1"
    },
    "union_adoption": {
      "git_blob": "37c3df9a24fc0458a585657f88404e9e1859115b",
      "bytes": 166837,
      "sha256": "3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe"
    },
    "union_ratification": {
      "git_blob": "321e5ec02bb23b2536c6dfbe8f1d014714c1d727",
      "bytes": 2337,
      "sha256": "9fffac6d6e5f314f4a448e6a180fa4d063d4ee36b3db67057427bb0c3b881b4b"
    },
    "union_receipt": {
      "git_blob": "fb052d169b5765891a0f200b3810a2e3ee8c8b2c",
      "bytes": 1949,
      "sha256": "01388839db62b684b6392d72fbbcac75ae75499ab55e4b432675a53480b11a2e"
    },
    "union_entry": {
      "git_blob": "80ff31268e2ef613e0febb0f227fb531bfa7d0c8",
      "bytes": 1141,
      "sha256": "b1e6d87cebf50fff8a499a09c2d6448eb2ac4ebce2d2581874a4e9e28c47817c"
    },
    "union_result": {
      "git_blob": "5e0eb848b38544fd5e2799c90e97e59217acfc0f",
      "bytes": 1330762,
      "sha256": "62ccaf9259656a49d9564dadc9cc95b5da69712a182486a34cb263fae9d272de"
    },
    "union_peer": {
      "git_blob": "c4e86498541b4d8793fc246cf26c581e505d28ff",
      "bytes": 3041,
      "sha256": "fb10d8b5d595f98be4d5927a07a5ca3acd974f861b1aef427b5319f76ca8de87"
    },
    "union_postcheck": {
      "git_blob": "861d82abec98a2638b9899e699b6dd66bd32546a",
      "bytes": 2575,
      "sha256": "efbd41415b5aacfd9dd12dcac5b4f14fee376bc34c5b3bd5c30b4814ae34528f"
    },
    "union_observation": {
      "git_blob": "8a229f788b1fb438ae1ad371a37348a12835bc71",
      "bytes": 89755,
      "sha256": "f1c9c2e636e9ae9be61acd4e4d558adaa9628215502af0bd66295745c0d1cd78"
    },
    "union_observer_receipt": {
      "git_blob": "d6a1cd1517499304b4fcba1207b327c5bbbc0b3d",
      "bytes": 2326,
      "sha256": "c1ddd37de28ecb5e82eb4861722f56fb26478cb2816ff94a248626eb868cc66e"
    },
    "union_observer_entry": {
      "git_blob": "9b5d2160a79efcc1fa01a3de7f7e3b3c3cf0ea82",
      "bytes": 1531,
      "sha256": "18f25cc808f876ca92836aa40010ba52cc0eed4ac63eb2e470ca2b05264ae8b7"
    },
    "observation": {
      "git_blob": "f713c86235ea3ad0f1d38f6972f5d5f16be52e1f",
      "bytes": 96648,
      "sha256": "d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0"
    },
    "observer_input": {
      "git_blob": "cb3d2683d7c24d59dd193eea2506b8746b8d4958",
      "bytes": 42462,
      "sha256": "d5679ac9d74c2ba0754cfe49c34a760decd902b56797b0ccc005bd0f05a8f2b6"
    },
    "observer_receipt": {
      "git_blob": "93b71d10e8bee0267d78cca68e261368e350ceb2",
      "bytes": 4181,
      "sha256": "cea0e0d5363463b32ada8c80918013f3f514daec11076966b98b0803eff5f5bb"
    },
    "observer_entry": {
      "git_blob": "4783e75d8d7aed43c53402ed29ce18c79a5ef55d",
      "bytes": 1263,
      "sha256": "cdedad6e93554962e8798154141ae087098ec2470e715517be1c23e08c4513cf"
    },
    "observer_peer": {
      "git_blob": "c7e5c002e92a328267a1ab187f24b053605f2ae2",
      "bytes": 2783,
      "sha256": "2bd8572742676303e7f5965ac12a2d43d088958f063a10b4a5675650c1ec8882"
    },
    "member_readback": {
      "git_blob": "a5f4b3b40ecf8b0635e22d54f3264ce3543620d0",
      "bytes": 21077,
      "sha256": "0f8da4d392381dca070339edcf803e1c5b274ede3db9947f3bbb79413367eb11"
    },
    "physical_stage_readback": {
      "git_blob": "52e3edd8b0428524618742ce85817102a5f6e770",
      "bytes": 27465,
      "sha256": "8b36455ec2f852383acdaf2b27b24c17d14273c99db00f66422a6c91cb572b1f"
    },
    "companion_stage_readback": {
      "git_blob": "b4680846b98f1a0c7260237fdbeace86136a8ee5",
      "bytes": 39384,
      "sha256": "61fe44aa38b895a73f9d1f2e24ba897220196ca64f528cb5c86830212eae5c92"
    },
    "raw_tree_metadata": {
      "git_blob": "f84375a7303f6f63861c70a4ee4a8e18ea44a7d4",
      "bytes": 19308,
      "sha256": "81c7ac8ed2df5aa5757e63b35d51bde4e120ca509ff36f9720428f8af88d5f62"
    },
    "original_log_entry": {
      "git_blob": "40e1d5d53104eb6f9dd1f2c88adff57854677baa",
      "bytes": 296,
      "sha256": "3f99f1c0f486bc3b76e892b964d0f928fcaddb6c8cb76f7bf3ece01c5726f1cd"
    },
    "current_manifest": {
      "git_blob": "83c9073f215236cd82bf77551be30ace8cae495d",
      "bytes": 205934,
      "sha256": "2a5c3475ca097f9161232f735168a74459987afab6d0fd8e6203aeeb862cdf22"
    },
    "current_release": {
      "git_blob": "47ef970a5ce1ce401e6c479f117b624edac7f716",
      "bytes": 1253,
      "sha256": "1972a78a54c9f7cfe18b3ef04425ab750e63ec559ad63389743da20c1f189a06"
    },
    "current_control_peer": {
      "git_blob": "d09f26b44c4693f7416c8308f7d1dc475b7e0b4a",
      "bytes": 2914,
      "sha256": "1731e1ee3c006a24346a7fb45a30d7921d28a03db7eff4b8252f8a9a547adca4"
    },
    "current_publisher_source": {
      "git_blob": "fc22743f1fd773ec684749f8615f36a8f3855f60",
      "bytes": 5163,
      "sha256": "12ed87a5618b4e3387ccec3b5501866f560193caa30c8dc991ee84499ff3fdd9"
    },
    "current_publication_receipt": {
      "git_blob": "6246b8d472fc9f4707ec24061a4a1aa5f111fac5",
      "bytes": 1098,
      "sha256": "2586e2b45c94a8b6de27048f56602c97a5dc9e05952a3eb7520f008638529be4"
    },
    "current_publication_entry": {
      "git_blob": "a4e08d2d919bd7d794332299bf36de8de47d540d",
      "bytes": 1573,
      "sha256": "d5889cb6f4f308443cda84e162aac7dbb2384cfd9b3be178f025c1a352f279ab"
    },
    "current_publication_result": {
      "git_blob": "838fa33767d18dd9562d894101f8bbf7601b5710",
      "bytes": 349,
      "sha256": "d0294d27c2963ead727e666c349bb55599bfe9cb8f1f18437c0c293ebaa91123"
    },
    "current_initial_stage_readback": {
      "git_blob": "9cbbfadd7d7524210b7f7158679d05c9f98e14fc",
      "bytes": 15007,
      "sha256": "08b68e35439e8427af429a6a984ac52fa5762515712718127d6f04c23dcff118"
    },
    "complete_validation_receipt": {
      "git_blob": "3cdf2bdab136e3a369ff3442efa53cb2b72d0d21",
      "bytes": 4841,
      "sha256": "e7d0402914ff2810339a8de37b525a91d8642e80fa8d08f2792cdc1fc0980231"
    },
    "complete_validation_result": {
      "git_blob": "e62daa221e661cb63961d375f668e2a2dfb79890",
      "bytes": 405257,
      "sha256": "8dd0d82b3eb18d1aa6999a4bb11eb1d9f6a6616b9f82f79c3a907dfa10f2f8cb"
    },
    "historical_native38_input_map": {
      "git_blob": "9891035de0398b4da740f0519fd5c5c0530b3705",
      "bytes": 15970,
      "sha256": "5ad28e8c8224ca728cf17be35e2df0a5fc1989f7b3ead8a0e41a6611489f0135"
    }
  },
  "execution_by_author": {
    "observer": 0,
    "adopter": 0,
    "source": 0,
    "type": 0,
    "provider": 0,
    "original_endpoints": 0,
    "refs": 0
  }
};
function validateFinite196Native39Adoption(input){
  const B=NATIVE39_ADOPTION_BINDINGS;
  const audit=[];
  const require=(ok,label)=>{audit.push({name:label,pass:!!ok});if(!ok)throw Error("Native39 adoption input: "+label);};
  const exact=(a,b,label)=>require(equal(a,b),label);
  const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
  const copy=v=>JSON.parse(JSON.stringify(v));
  const read=(w,label,pin)=>{
    require(w&&typeof w.raw==="string"&&pinOK(w.pin),label+" complete wrapper");
    exact(textPin(w.raw),w.pin,label+" complete byte identity");
    if(pin)exact(w.pin,pin,label+" exact immutable authority");
    return JSON.parse(w.raw);
  };
  exact(input.schema,"P196_FINITE196_NATIVE39_ADOPTION_BUILDER_INPUT_V1","exact current input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete current document map");
  exact(Object.keys(D).sort(),Object.keys(B.document_pins).sort(),"all exact current input roles");
  const values={};
  for(const [key,pin] of Object.entries(B.document_pins)){
    if(key==="current_publisher_source"){
      require(D[key]&&typeof D[key].raw==="string"&&pinOK(D[key].pin),"complete publisher source");
      exact(textPin(D[key].raw),pin,"whole publisher identity");exact(D[key].pin,pin,"publisher wrapper identity");
    }else values[key]=read(D[key],key,pin);
  }
  for(const [key,record] of Object.entries(B.records))exact(values[key],record,"entire exact current metadata record "+key);
  const retainedMap=values.historical_native38_input_map;
  exact([retainedMap.schema,retainedMap.input_schema,retainedMap.source,retainedMap.bindings],
    ["P196_NATIVE38_ADOPTER_INPUT_MAP_V1","P196_FINITE196_NATIVE38_ADOPTION_BUILDER_INPUT_V1",B.historical_native38_source,B.historical_native38_bindings],
    "retained Native38 exact validation interface");
  const retainedInput=input.retained_native38;
  require(retainedInput&&typeof retainedInput==="object","complete retained Native38 input hydration");
  exact(retainedInput.schema,retainedMap.input_schema,"retained input schema");
  for(const group of ["documents","retained_native37_documents"]){
    require(retainedInput[group]&&typeof retainedInput[group]==="object","retained complete group "+group);
    exact(Object.keys(retainedInput[group]).sort(),Object.keys(retainedMap[group]).sort(),"all exact retained roles "+group);
    for(const [key,pin] of Object.entries(retainedMap[group])){
      const w=retainedInput[group][key];require(w&&typeof w.raw==="string"&&pinOK(w.pin),"retained whole wrapper "+group+"."+key);
      exact(w.pin,pin,"retained immutable identity "+group+"."+key);
    }
  }
  const retained=verifyRetainedNative38History(retainedInput);
  exact(retained.status,"VALIDATED_RETAINED_NATIVE38_GATES_ONLY","all unchanged Native38 and older validation gates passed");
  const plan=values.plan,prior=values.prior_providers,ledger=values.prior_consumption,priorAdoption=values.prior_adoption,ratification38=values.prior_ratification;
  const union=values.union_providers,unionAdoption=values.union_adoption,unionRatification=values.union_ratification,unionReceipt=values.union_receipt;
  const unionResult=values.union_result,unionEntry=values.union_entry,unionPeer=values.union_peer,unionPostcheck=values.union_postcheck,unionObservation=values.union_observation;
  const obs=values.observation,observedInput=values.observer_input,rawReadback=values.member_readback,physicalReadback=values.physical_stage_readback,companionReadback=values.companion_stage_readback;
  exact([prior.schema,prior.status],["P196_ACTUAL203_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE38_PARTITION_ADOPTED"],"exact original203 authority schema");
  exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[203,203,113548136],"exact original203 count and byte total");
  exact(prior.providers,retained.retainedProviders,"all203 original rows satisfy retained source/type/axiom gates");
  exact([prior.adoption,prior.current1146],[D.prior_adoption.pin,D.prior_consumption.pin],"original203 adoption/current identity");
  exact([priorAdoption.schema,priorAdoption.status],["P196_FINITE196_NATIVE38_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE38_PARTITION"],"exact prior complete adoption");
  exact(priorAdoption.source_and_type_admissions,retained.admissions,"all five retained Native38 admissions");
  exact([priorAdoption.consumed,priorAdoption.rejected_sources,priorAdoption.uninvoked,priorAdoption.unresolved_sources,priorAdoption.no_source_entry,priorAdoption.held_source_objects],
    [retained.consumed,retained.rejected,retained.uninvoked,retained.unresolved,retained.notEntered,retained.heldSourceObjects],"entire original Native38 mixed partition");
  exact(ledger.excluded_source_ids,retained.ids,"all prior1146 consumed identities");
  exact([ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1146,1146,1146],"unique exact current1146");
  exact(prior.binary_full_readback,{prior198:retained.prior.binary_full_readback,native38:retainedInput.documents.member_readback.pin},"literal outer prior198/native38 binary custody");
  exact(ratification38.actual_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin},"actual203 ratified output identities");
  exact([ratification38.schema,ratification38.status,ratification38.counts.providers,ratification38.counts.exclusions,ratification38.counts.object_bytes],
    ["P196_NATIVE38_ROOT_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS",203,1146,113548136],"ratified original203 count scope");
  exact(ratification38.admitted,priorAdoption.source_and_type_admissions,"ratified prior admitted rows");
  exact([ratification38.rejected,ratification38.uninvoked,ratification38.held_source_objects],[priorAdoption.rejected_sources,priorAdoption.uninvoked,priorAdoption.held_source_objects],"ratified prior rejected/uninvoked/held rows");
  exact(ratification38.execution,{publisher:1,native:1,source:9,imported_type:7,original_job_log:1,observer_invocations:1,observer_completions:1,valid_observations:1,data_adopter:1},"actual Native38 distinct invocation history");
  exact([plan.baseline.actual203,plan.baseline.current1146,plan.baseline.native38_adoption,plan.baseline.native38_ratification],
    [D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin,D.prior_ratification.pin],"original39 control baseline remains203");
  exact([plan.prior_actual_authority.adoption,plan.prior_actual_authority.ratification],[D.prior_adoption.pin,D.prior_ratification.pin],"plan retains exact actual38 history");
  exact(plan.prior_actual_authority.native38_actual_authority,{...ratification38.actual_authority,ratification:D.prior_ratification.pin},"plan exact actual203 authority and ratification");
  exact(plan.prior_actual_authority.native38_publication_history,priorAdoption.current_native38_publication_history,"prior publication history remains literal");
  exact(plan.prior_actual_authority.native38_observer_execution,{result:priorAdoption.observer_result,entry:retainedInput.documents.observer_entry.pin,peer:priorAdoption.observer_peer,receipt:priorAdoption.actual_observer_receipt,actual_invocations:priorAdoption.observer_execution.actual_observer_invocations,complete_results:priorAdoption.observer_execution.complete_results,valid_results:priorAdoption.observer_execution.valid_results},"prior observer explicit plan selectors and counts");
  for(const key of B.preserved_history_keys)require(Object.prototype.hasOwnProperty.call(priorAdoption,key),"retained historical field "+key);
  exact([union.schema,union.status],["P196_ACTUAL205_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_HELD_NATIVE38_TYPE1_PARTITION_ADOPTED"],"actual held union authority schema");
  exact([union.providers.length,union.counts.providers,union.counts.total_object_bytes],[205,205,116076432],"actual205 provider count and bytes");
  exact([union.retained_actual203,union.retained_native38_adoption,union.adoption,union.current1146],[D.prior_providers.pin,D.prior_adoption.pin,D.union_adoption.pin,D.prior_consumption.pin],"held union exact prior/output roles");
  exact(union.providers.slice(0,203),prior.providers,"first203 complete held-union rows literal");
  exact(union.providers.slice(203),unionAdoption.source_and_type_admissions,"only exact two held qualification rows appended");
  exact(unionAdoption.source_and_type_admissions,unionObservation.qualification_candidates,"complete held observer candidate rows preserved");
  exact([unionAdoption.schema,unionAdoption.status],["P196_HELD_NATIVE38_TYPE1_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_HELD_SOURCE_AND_CORRECTED_TYPE_UNION"],"exact held source/type adoption");
  exact([unionAdoption.prior_actual203,unionAdoption.prior_current1146,unionAdoption.prior_adoption,unionAdoption.prior_ratification],
    [D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin,D.prior_ratification.pin],"held union actual203 provenance");
  exact(unionAdoption.current_source_consumption,{before:D.prior_consumption.pin,after:D.prior_consumption.pin,count:1146,delta:0,raw_bytes_unchanged:true},"held type qualification leaves source consumption literal");
  exact([unionAdoption.source_recompilations,unionAdoption.provider_recompilations,unionAdoption.imported_driver_reexecutions_by_builder,unionAdoption.original_endpoint_requests,unionAdoption.original_failed_driver_credit],[0,0,0,0,0],"held union has no proof replay or failed-driver credit");
  exact(union.binary_full_readback,unionAdoption.binary_full_readback,"whole held union binary custody");
  exact(union.binary_full_readback.prior203,prior.binary_full_readback,"held binary prior203 custody literal");
  exact([unionRatification.schema,unionRatification.status,unionRatification.provider_count,unionRatification.source_exclusion_count,unionRatification.total_object_bytes],
    ["P196_HELD_NATIVE38_TYPE1_ROOT_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL205_CURRENT1146",205,1146,116076432],"actual Root ratified205 authority");
  exact([unionRatification.adoption,unionRatification.providers,unionRatification.current,unionRatification.entry,unionRatification.result,unionRatification.receipt,unionRatification.peer,unionRatification.postcheck],
    [D.union_adoption.pin,D.union_providers.pin,D.prior_consumption.pin,D.union_entry.pin,D.union_result.pin,D.union_receipt.pin,D.union_peer.pin,D.union_postcheck.pin],"held union immutable actual chain");
  exact(unionRatification.execution,{adopter:1,observer_replay:0,source_replay:0,type_replay:0,provider_recompile:0,original_endpoint_requests:0},"one actual held data adoption and no replay");
  exact([unionReceipt.adopter_invocations,unionReceipt.observer_invocations,unionReceipt.native_source_type_invocations,unionReceipt.original_endpoint_requests],[1,0,0,0],"held actual receipt invocation scope");
  exact(unionReceipt.documents,{adoption:D.union_adoption.pin,current:D.prior_consumption.pin,providers:D.union_providers.pin},"held receipt exact derived documents");
  exact([unionReceipt.result,unionReceipt.entry,unionReceipt.peer,unionReceipt.postcheck],[D.union_result.pin,D.union_entry.pin,D.union_peer.pin,D.union_postcheck.pin],"held receipt actual evidence pins");
  exact([unionEntry.source,unionEntry.peer,unionEntry.actual_observation,unionEntry.data_calls_authorized,unionEntry.automatic_retry,unionEntry.native_calls,unionEntry.original_endpoint_calls],
    [unionRatification.source,D.union_peer.pin,D.union_observation.pin,1,false,0,0],"held actual entry exact source/observer scope");
  exact([unionPeer.source,unionPeer.findings,unionPeer.actual_adopter_invocations],[unionRatification.source,[],0],"held distinct preparation peer");
  exact([unionResult.schema,unionResult.status],["P196_HELD_NATIVE38_TYPE1_ADOPTION_DOCUMENT_RESULT_V1","COMPLETE_DATA_ONLY_HELD_TYPE_ADOPTION_DOCUMENTS_BUILT"],"completed held data result");
  exact(read(unionResult.documents.providers,"held result whole providers",D.union_providers.pin),union,"actual held result205 complete bytes");
  exact(read(unionResult.documents.adoption,"held result whole adoption",D.union_adoption.pin),unionAdoption,"actual held adoption complete bytes");
  exact(read(unionResult.documents.current,"held result unchanged current",D.prior_consumption.pin),ledger,"actual held current1146 raw identity");
  exact([unionObservation.status,unionObservation.findings,unionObservation.complete_partition,unionObservation.current_member_count,unionObservation.source_consumption_delta,unionObservation.provider_union_performed],
    ["VERIFIED_COMPLETE_TYPE_ONLY_PARTITION_WITH_ADMISSION_CANDIDATES",[],true,27,0,false],"actual held observer complete two-type evidence");
  const heldObserverReceipt=values.union_observer_receipt,heldObserverEntry=values.union_observer_entry;
  exact([heldObserverReceipt.result,heldObserverReceipt.entry,heldObserverReceipt.observer_invocations,heldObserverReceipt.native_invocations,heldObserverReceipt.original_endpoint_requests],
    [D.union_observation.pin,D.union_observer_entry.pin,1,0,0],"held observer actual single receipt");
  exact([unionAdoption.observation,unionAdoption.observer_receipt,unionAdoption.observer_entry],[D.union_observation.pin,D.union_observer_receipt.pin,D.union_observer_entry.pin],"held adoption exact observation/receipt/entry");
  exact([heldObserverEntry.observer_invocations_authorized,heldObserverEntry.source_compiler_invocations,heldObserverEntry.type_compiler_invocations,heldObserverEntry.original_endpoints,heldObserverEntry.provider_union_authorized],[1,0,0,0,false],"held observer no source/type/union action");
  require(unionPostcheck.findings.length===0&&unionPostcheck.checks.every(r=>r.pass===true),"independent held postchecks all pass");
  for(const row of union.providers.slice(203)){
    const held=priorAdoption.held_source_objects.find(r=>r.module===row.module);
    require(held!==undefined,"new union row was original Native38 held object");
    exact([row.source,row.object],[held.source,held.object],"held original source/object remain literal");
    require(pinOK(row.driver)&&!equal(row.driver,held.driver),"separate corrected driver differs from original failed driver");
    exact(row.corrected_type_contract.complete_public_type.source,row.source,"complete corrected public type refers to the held original source");
    require(pinOK(row.original_source_API)&&pinOK(row.original_source_peer)&&row.corrected_type_contract&&typeof row.corrected_type_contract==="object","separate original source API and corrected type contract");
    const originalSelected=priorAdoption.selected_source_evidence.find(r=>r.module===row.module);
    require(originalSelected!==undefined,"retained original held source API evidence");
    exact([row.original_source_API,row.original_source_peer],[originalSelected.source_API,originalSelected.source_peer],"original source API and peer literal");
    exact([row.source_consumption_delta,row.source_recompilations,row.provider_recompilations,row.old_failed_driver_credit],[0,0,0,0],"held row keeps original failed-driver credit closed");
    require(!plan.targets.some(t=>t.module===row.module||equal(t.source,row.source)),"held rows disjoint from current six original targets");
  }
  require(new Set(union.providers.map(r=>r.module)).size===205,"unique complete union module table");
  exact(union.providers.reduce((n,r)=>n+r.object.bytes,0),116076432,"entire actual205 object-byte total");
  exact(plan.expected_restore.providers.length,203,"original restore remains203 not205");

  exact(plan.counts,B.expected_counts,"frozen six-source counts");
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy203 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"actual39 original203 execution origin");
  exact(plan.concurrent_held_union_policy.original_provider_table,D.prior_providers.pin,"observer original203 authority is immutable");
  exact([plan.concurrent_held_union_policy.observer_rebase_allowed,plan.concurrent_held_union_policy.later_data_union_requires_exact_ratified_authority],[false,true],"explicit concurrent held-union boundary");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact actual observer input");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){native[name]=read(observedInput.documents[name],"actual original "+name);refs[name]=observedInput.documents[name].pin;}
  exact(Object.keys(observedInput.documents).sort(),["activation","custody","inventory","jobs","result","run"],"all six original document roles");
  exact(obs.schema,"P196_FINITE196_NATIVE39_OBSERVATION_V1","current observation schema");
  require(["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","VERIFIED_INCOMPLETE_NATIVE_OUTPUT","VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"].includes(obs.status),"verified actual observation status");
  exact(obs.findings,[],"no actual observation findings");
  require(Array.isArray(obs.checks)&&obs.checks.length>0&&obs.checks.every(r=>r.pass===true)&&obs.comparisons===obs.checks.length,"all actual observer predicates pass");
  exact(obs.plan,B.plan,"actual observer exact plan");
  exact(obs.documents,refs,"all six original observer document pins");
  exact([obs.run_id,obs.job_id,obs.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"observation exact actual origin");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"actual observer no replay");
  exact([native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"],"sole terminal original run");
  require(Array.isArray(native.jobs.jobs)&&native.jobs.jobs.length===1,"one original native job");
  exact([native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"],"sole terminal original job identity");
  exact(native.activation,plan.original_activation,"entire original published activation");
  exact(refs.activation,plan.frozen.activation,"original activation byte identity");
  const inv=native.inventory,custody=native.custody;
  exact([native.result.schema,native.result.run_id,native.result.head],["P196_FINITE196_NATIVE39_RESULT_V1",B.origin.run_id,B.origin.head],"actual original result origin");
  exact(native.result.inventory,refs.inventory,"original result inventory identity");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE39_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"exact whole current inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"complete original member inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"actual observer read every original member");
  exact(refs.custody,B.actual_evidence.custody,"exact raw Root custody identity");
  exact(custody,B.current_custody_record,"whole actual Root custody record retained");
  exact([custody.schema,custody.status],["P196_ROOT_NATIVE39_ORIGINAL_CUSTODY_V1","COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING"],"actual immutable pre-observation custody schema");
  exact(custody.origin,B.origin,"current custody full original origin");
  for(const key of ["run","jobs","result","inventory"])exact(custody[key],refs[key],"direct current custody pin "+key);
  exact([custody.activation_published,custody.activation_values_equal],[refs.activation,true],"distinct activation serialization preserves whole values");
  exact(custody.activation_saved,inv.files.find(r=>r.path==="ACTIVATE.json").pin,"actual saved activation member identity");
  require(!equal(custody.activation_saved,refs.activation),"distinct published and native serialization pins retained");
  exact([custody.member_readback,custody.physical_readback,custody.physical_checkpoint],[D.member_readback.pin,D.physical_stage_readback.pin,B.actual_evidence.physical_commit],"current custody physical whole-read chain");
  exact([custody.raw_tree,custody.current_members,custody.current_bytes,custody.full_binary_readback],[inv.raw_tree,inv.file_count,inv.total_bytes,6],"complete current custody counts");
  exact([custody.source_compiler_invocations,custody.type_compiler_invocations,custody.prior_provider_compiler_invocations],[6,3,0],"exact original source/type entries and no accepted-source recompile");
  exact([custody.source_and_type_pass,custody.source_rejected,custody.uninvoked],[[1,2,4],[0,3,5],[]],"Root preserved measured source/type partition");
  exact([custody.observer_invocations,custody.adopter_invocations],[0,0],"immutable custody pre-observation snapshot stays truthful");
  exact([rawReadback.schema,rawReadback.status],["P196_ROOT_NATIVE39_COMPLETE_MEMBER_READBACK_V1","ALL71_ORIGINAL_MEMBERS_WHOLE_BYTES_VERIFIED"],"current single-stage whole member schema");
  exact([rawReadback.run_id,rawReadback.head,rawReadback.inventory,rawReadback.raw_tree],[B.origin.run_id,B.origin.head,refs.inventory,inv.raw_tree],"whole member readback original identities");
  exact([rawReadback.physical_checkpoint,rawReadback.physical_readback],[B.actual_evidence.physical_commit,D.physical_stage_readback.pin],"whole member physical checkpoint");
  exact([rawReadback.file_count,rawReadback.unique_blob_count,rawReadback.total_bytes,rawReadback.text_count,rawReadback.binary_count,rawReadback.findings],[inv.file_count,inv.unique_blob_count,inv.total_bytes,65,6,[]],"complete71/65text/6binary cardinality");
  require(Array.isArray(rawReadback.members)&&rawReadback.members.length===inv.file_count,"every whole current member represented");
  require(rawReadback.members.every(r=>r.whole_read===true),"every original member fully read");
  const binaryRows=rawReadback.members.filter(r=>r.path.endsWith(".olean"));
  exact(binaryRows.length,6,"all six complete original binary objects");
  for(const row of binaryRows)exact(row.physical_commit,B.actual_evidence.physical_commit,"binary whole physical origin "+row.path);
  const rb={...rawReadback,members:rawReadback.members.map(r=>({path:r.path,pin:r.pin,matched:r.whole_read===true}))};
  const physicalPaths=new Map(),companionPaths=new Map();
  for(const [record,bound,paths,label] of [[physicalReadback,B.actual_physical_checkpoint,physicalPaths,"original"],[companionReadback,B.actual_companion_checkpoint,companionPaths,"companion"]]){
    exact([record.schema,record.status,record.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"complete "+label+" placement");
    exact([record.commit,record.tree,record.parent,record.paths],[bound.commit,bound.tree,bound.parent,bound.paths],"exact "+label+" checkpoint tuple");
    require(Array.isArray(record.checks)&&record.checks.length===record.paths,"all "+label+" placement rows");
    for(const row of record.checks){require(typeof row.path==="string"&&!paths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched "+label+" path");paths.set(row.path,row.sha);}
  }
  const rawPrefix=plan.checkpoint_root+"/original/",metadataPrefix=plan.checkpoint_root+"/";
  exact([rawPrefix,metadataPrefix],[B.actual_member_prefix,B.actual_metadata_prefix],"exact original path prefixes");
  exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).sort(),inv.files.map(r=>rawPrefix+r.path).sort(),"exact physical current71 prefix");
  for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"exact original physical member "+row.path);
  const rawTree=values.raw_tree_metadata;
  exact([rawTree.sha,rawTree.truncated],[inv.raw_tree,false],"whole original raw tree metadata");
  exact(rawTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0])),inv.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole original tree exactly equals inventory");
  const originalCompanions={"ORIGINAL_RUN.json":refs.run,"ORIGINAL_JOBS.json":refs.jobs,"RESULT.json":refs.result,"INVENTORY.json":refs.inventory,"RAW_TREE.json":D.raw_tree_metadata.pin,"ORIGINAL_LOG.txt":custody.original_log,"LOG_ENTRY.json":D.original_log_entry.pin,"PUBLISHER_ENTRY.json":D.current_publication_entry.pin,"PUBLISHER_RESULT.json":D.current_publication_result.pin};
  for(const [name,pin] of Object.entries(originalCompanions)){require(pinOK(pin),"full original companion pin "+name);exact(physicalPaths.get(metadataPrefix+name),pin.git_blob,"exact original physical companion "+name);}
  const observationCompanions={"ORIGINAL_CUSTODY.json":refs.custody,"COMPLETE_MEMBER_READBACK.json":D.member_readback.pin,"observer/ROOT_PEER.json":B.observer_peer,"observer/ENTRY.json":D.observer_entry.pin,"observer/ACTUAL_RESULT.json":D.observation.pin,"observer/RECEIPT.json":D.observer_receipt.pin,"observer-bound/OBSERVER.js":B.observer,"observer-bound/PLAN.json":B.plan,"observer-bound/INTERFACE.json":B.observer_interface,"observer-bound/INPUT.json":D.observer_input.pin,"PUBLISHER_RECEIPT.json":D.current_publication_receipt.pin};
  for(const [name,pin] of Object.entries(observationCompanions))exact(companionPaths.get(metadataPrefix+name),pin.git_blob,"exact physical observer companion "+name);
  const logEntry=values.original_log_entry;
  exact([logEntry.schema,logEntry.run_id,logEntry.job_id,logEntry.head,logEntry.attempt,logEntry.run_number,logEntry.requests_authorized,logEntry.automatic_retry],["P196_ROOT_NATIVE39_ORIGINAL_LOG_ENTRY_V1",B.origin.run_id,B.origin.job_id,B.origin.head,1,1,1,false],"exact sole original log entry");
  exact([custody.log_entry,custody.original_log,custody.original_log_requests],[D.original_log_entry.pin,B.actual_evidence.original_log,1],"original log whole pin and single-request custody");
  const observerReceipt=values.observer_receipt,observerEntry=values.observer_entry,observerPeer=values.observer_peer;
  exact([observerReceipt.schema,observerReceipt.status],["P196_ROOT_NATIVE39_OBSERVER_RECEIPT_V1","ACTUAL_BOUND_OBSERVER_COMPLETED_ONCE"],"current actual observer receipt");
  exact([observerReceipt.entry,observerReceipt.result,observerReceipt.source,observerReceipt.plan,observerReceipt.input,observerReceipt.root_peer],
    [D.observer_entry.pin,D.observation.pin,B.observer,B.plan,D.observer_input.pin,B.observer_peer],"current observer exact entry/source/input/result");
  exact(observerReceipt.origin,{run:B.origin.run_id,job:B.origin.job_id,head:B.origin.head},"receipt exact compact origin selector");
  exact([observerReceipt.result_status,observerReceipt.comparisons,observerReceipt.findings,observerReceipt.all_current_members_read,observerReceipt.current_member_count,observerReceipt.source_dispositions,observerReceipt.admitted_source_count,observerReceipt.admitted_full_types,observerReceipt.admitted_ordered_audits],
    [obs.status,obs.comparisons,[],true,inv.file_count,obs.source_dispositions,obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],"receipt exactly reflects the completed whole observation");
  exact([observerReceipt.actual_observer_invocations,observerReceipt.actual_native_or_provider_execution_by_observer,observerReceipt.old_original_endpoint_requests,observerReceipt.automatic_retry_allowed],[1,0,0,false],"one actual observer and no native/original replay");
  exact([observerEntry.schema,observerEntry.status],["P196_ROOT_NATIVE39_OBSERVER_ENTRY_V1","ENTERING_EXACT_BOUND_OBSERVER_ONCE"],"exact sole actual observer entry");
  exact([observerEntry.source,observerEntry.plan,observerEntry.input,observerEntry.root_peer,observerEntry.origin],[B.observer,B.plan,D.observer_input.pin,B.observer_peer,observerReceipt.origin],"actual observer entry subject/origin");
  exact([observerEntry.member_count,observerEntry.member_bytes,observerEntry.invocation_number,observerEntry.automatic_retry_allowed,observerEntry.native_source_compiler_invocations,observerEntry.type_compiler_invocations],[inv.file_count,inv.total_bytes,1,false,0,0],"actual entry whole member counts and isolated boundary");
  exact([observerPeer.schema,observerPeer.status,observerPeer.findings],["P196_ROOT_NATIVE39_BOUND_OBSERVER_PEER_V1","CLOSED_BOUND_OBSERVER_CURRENT_EVIDENCE_REVIEW",[]],"distinct bound observer review closed");
  exact(observerPeer.subject,{source:B.observer,plan:B.plan,input:D.observer_input.pin},"current exact observer review subject");
  exact([observerPeer.static_checker,observerPeer.static_input_map,observerPeer.exact_reproduced_checks,observerPeer.static_comparisons],[B.observer_static_review.checker,B.observer_static_review.input_map,B.observer_static_review.checks,473],"complete reproduced current observer static");
  require(observerPeer.root_checks.length===5&&observerPeer.root_checks.every(r=>r.ok===true)&&observerPeer.comparison_count===478,"all five Root joins plus473 complete checks");
  exact([observerPeer.actual_custody,observerPeer.whole_member_readback,observerPeer.physical_checkpoint,observerPeer.member_count,observerPeer.member_bytes,observerPeer.pre_entry_all_members_rehydrated],[refs.custody,D.member_readback.pin,B.actual_evidence.physical_commit,inv.file_count,inv.total_bytes,true],"distinct review whole current-byte bindings");
  exact(observerPeer.execution,{observer:0,source_compiler:0,type_compiler:0,original_endpoint:0},"distinct review remains pure");

  exact(plan.current_publication_history,B.current_native39_publication_history,"whole actual39 publication history");
  exact(plan.complete_validation_preflight,B.actual_complete_validation_preflight,"whole separate complete Python data gate");
  exact(plan.syntax_only_preflight,B.actual_syntax_preflight,"historical syntax-only qualification retained");
  const publicationReceipt=values.current_publication_receipt,publicationEntry=values.current_publication_entry,publicationSuccess=values.current_publication_result;
  exact([publicationReceipt.schema,publicationReceipt.status],["P196_ROOT_NATIVE39_ACTIVATION_PUBLISHER_RECEIPT_V1","ACTIVATION_PUBLISHED_AND_ORIGINAL_RUN_OBSERVED"],"actual current publisher receipt schema");
  exact([publicationReceipt.entry,publicationReceipt.publisher,publicationReceipt.result,publicationReceipt.activation],[D.current_publication_entry.pin,B.control_publisher,D.current_publication_result.pin,refs.activation],"current publisher complete immutable chain");
  exact([publicationReceipt.stage,publicationReceipt.head,publicationReceipt.run_id,publicationReceipt.job_id,publicationReceipt.successful_ref_updates,publicationReceipt.native_invocations,publicationReceipt.automatic_retry],[B.origin.stage,B.origin.head,B.origin.run_id,B.origin.job_id,1,1,false],"one current activation and actual original registration");
  exact([publicationEntry.schema,publicationEntry.publisher,publicationEntry.controller,publicationEntry.manifest,publicationEntry.peer,publicationEntry.release],["P196_ROOT_NATIVE39_ACTIVATION_PUBLISHER_ENTRY_V1",B.control_publisher,plan.frozen.controller,plan.frozen.manifest,plan.frozen.control_peer,plan.frozen.release],"exact current publisher entry");
  exact([publicationEntry.stage_commit,publicationEntry.stage_readback,publicationEntry.automatic_native_retry],[B.origin.stage,D.current_initial_stage_readback.pin,false],"publisher actual original parent");
  exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.ref.success,publicationSuccess.checks],[B.origin.stage,B.origin.head,refs.activation,true,6],"original publication six parent checks");
  exact([native.activation.controller,native.activation.manifest,native.activation.workflow,native.activation.peer,native.activation.release],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"actual activation exact frozen source controls");
  exact([native.activation.source_count,native.activation.full_public_type_count,native.activation.ordered_audit_count,native.activation.prior_provider_compiler_invocations_authorized],[6,11,11,0],"frozen six sources eleven types and no provider recompile");
  exact([B.current_native39_publication_history.publisher_invocations,B.current_native39_publication_history.actual_native_activations],[1,1],"whole current publisher/native history");
  const publisherSource=D.current_publisher_source;
  for(const token of ['const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});','checks:checks.length','return{activation_absent:true};','throw Error("native39 actual-parent mismatch "+name)','force:false','release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"','Object.prototype.hasOwnProperty.call(release,k)'])require(publisherSource.raw.includes(token),"literal reviewed publisher guard "+token);
  const rootRelease=values.current_release,rootPeer=values.current_control_peer,currentManifest=values.current_manifest;
  exact([rootRelease.schema,rootRelease.status],["P196_ROOT_FINITE196_NATIVE39_RELEASE_V1","ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"],"exact current flat release");
  for(const [key,pin] of Object.entries({controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,peer:plan.frozen.control_peer}))exact(rootRelease[key],pin,"literal current flat release "+key);
  exact([rootRelease.source_count,rootRelease.full_public_types,rootRelease.ordered_axiom_audits,rootRelease.prior_provider_compilations,rootRelease.automatic_retry_allowed],[6,11,11,0,false],"release fixed scope and no replay");
  exact([rootPeer.schema,rootPeer.status,rootPeer.findings],["P196_ROOT_FINITE196_NATIVE39_CONTROL_PEER_V1","CLOSED_COMPACT_FINITE196_NATIVE39_CONTROL",[]],"actual current control peer closed");
  exact(rootPeer.subject,{controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,publisher:B.control_publisher},"whole current control subject");
  exact([rootPeer.static_comparisons,rootPeer.exact_author_bytes,rootPeer.actual_gate_comparisons,rootPeer.comparison_count],[3752,true,23,3775],"entire actual control review");
  exact([rootPeer.fixed_counts,currentManifest.counts,currentManifest.limits],[plan.counts,plan.counts,plan.limits],"literal frozen counts and limits");
  exact(currentManifest.baseline,plan.baseline,"entire original203 manifest baseline");
  exact(currentManifest.current_consumption,{authority:D.prior_consumption.pin,count:1146,excluded_source_ids:ledger.excluded_source_ids},"unchanged full original1146 source ledger");
  exact(currentManifest.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),plan.expected_inputs_verified.verified,"all six exact current source/driver/API/peer tuples");
  exact([plan.expected_inputs_verified.manifest,plan.expected_inputs_verified.baseline,plan.expected_inputs_verified.counts,plan.expected_inputs_verified.excluded_source_count],[plan.frozen.manifest,plan.baseline,plan.counts,1146],"exact full original verification output");
  const initialStageReadback=values.current_initial_stage_readback;
  exact([initialStageReadback.schema,initialStageReadback.status,initialStageReadback.commit,initialStageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.origin.stage,0],"actual current control-stage byte custody");
  require(initialStageReadback.checks.length===initialStageReadback.paths&&initialStageReadback.checks.every(r=>r.matched===true),"all current stage placements exact");
  const expectedControlRows=["controller","manifest","workflow","peer","release"].map(name=>({name,path:name==="workflow"?plan.workflow_path:plan.checkpoint_root+"/"+({controller:"CONTROLLER.py",manifest:"MANIFEST.json",peer:"PEER.json",release:"ROOT_RELEASE.json"}[name]),pin:plan.frozen[name==="peer"?"control_peer":name]}));
  for(const row of expectedControlRows)require(initialStageReadback.checks.some(x=>x.path===row.path&&x.sha===row.pin.git_blob&&x.matched===true),"canonical current staged control "+row.name);
  const gateReceipt=values.complete_validation_receipt,gateResult=values.complete_validation_result;
  exact([gateReceipt.schema,gateReceipt.status,gateReceipt.findings],["P196_ROOT_NATIVE39_COMPLETE_DATA_GATE_RECEIPT_V1","COMPLETE_EXACT_DATA_VALIDATION_PASSED_CLOSED",[]],"actual complete isolated data gate closed");
  exact([gateReceipt.source,gateReceipt.input,gateReceipt.controller,gateReceipt.manifest,gateReceipt.result],[B.actual_complete_validation_preflight.checker,B.actual_complete_validation_preflight.input,plan.frozen.controller,plan.frozen.manifest,D.complete_validation_result.pin],"gate exact checker/input/controller/manifest/result roles");
  exact([rootRelease.complete_data_validation,rootPeer.actual_python_gate,publicationEntry.complete_data_gate],[D.complete_validation_receipt.pin,D.complete_validation_receipt.pin,D.complete_validation_receipt.pin],"control/publisher bind separate actual full Python gate");
  exact([gateResult.schema,gateResult.status,gateResult.input,gateResult.documents_whole_read,gateResult.document_bytes,gateResult.findings],["P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_RESULT_V1","PASS_COMPLETE_PINNED_VALIDATION",B.actual_complete_validation_preflight.input,398,46106998,[]],"actual gate all398 whole documents");
  require(Array.isArray(gateResult.cases)&&gateResult.cases.length===1,"exact sole data validation case");
  const gateCase=gateResult.cases[0];
  exact([gateCase.name,gateCase.controller,gateCase.manifest,gateCase.actual_outcome,gateCase.matches_expected,gateCase.exception,gateCase.require_evaluations,gateCase.validate_inputs_distinct_require_sites,gateCase.validate_inputs_predicate_sites.length,gateCase.validate_inputs_unvisited_require_sites,gateCase.require_failures,gateCase.api_adapter_attempts],["fresh_native39_full_validation",plan.frozen.controller,plan.frozen.manifest,"RETURNED",true,null,2890,367,367,[],[],[]],"every complete actual Python predicate reached successfully");
  exact(gateCase.inputs_verified,plan.expected_inputs_verified,"full actual original verification output equals reviewed plan");
  exact([gateReceipt.require_evaluations,gateReceipt.predicate_sites,gateReceipt.unvisited_sites],[2890,367,0],"actual complete gate counters");
  exact([gateResult.execution.data_only_checker_invocations,gateResult.execution.extracted_validate_inputs_invocations],[1,1],"single isolated data gate execution");
  for(const key of ["whole_controller_module_execution","controller_main_invocations","runtime_installs","provider_restores","source_compiler_invocations","imported_type_compiler_invocations","original_endpoint_requests","observer_invocations","adopter_invocations","publisher_invocations"])exact(gateResult.execution[key],0,"complete data gate no "+key);
  exact([native.result.old_original_endpoint_requests,native.result.git_ref_changes],[0,0],"actual native result no old endpoint/ref action");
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
  if(consumed.length)exact(obs.restored_providers,203,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===203,"preentry restore scope");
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
  const totalProviders=205+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1146+consumed.length,"only actually consumed fresh identities added");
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
  const heldSourceStates=rejected.filter(s=>s.status==="SOURCE_PASS_TYPE_REJECTED"||s.status==="SOURCE_PASS_TYPE_TIMEOUT");
  const heldSourceObjects=heldSourceStates.map(s=>{
    const t=targets[s.index],folder="source_"+s.index,tf=folder+"_public_types";
    require(s.held_object&&pinOK(s.held_object)&&s.held_object.bytes>0,"positive held original source object "+s.index);
    exact(member(folder+"/"+t.module.split(".").at(-1)+".olean"),s.held_object,"whole held object exact original member "+s.index);
    exact(member(folder+"/SOURCE.lean.txt"),t.source,"literal held source "+s.index);
    exact(member(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"literal rejected type driver "+s.index);
    const qualified=read(D["held_qualified_"+s.index],"held non-adoptable original receipt "+s.index,member(folder+"/QUALIFIED_RECEIPT.json"));
    exact([qualified.index,qualified.module,qualified.source,qualified.original.status,qualified.original.candidate_object,qualified.usable_fresh_object],[s.index,t.module,t.source,"PASS",s.held_object,false],"held original source PASS remains outside qualification "+s.index);
    require(["REJECTED","TIMEOUT"].includes(qualified.imported_type_audit.status),"held imported type audit failed "+s.index);
    exact(qualified.status,"IMPORT_TYPE_AUDIT_"+qualified.imported_type_audit.status,"explicit held qualification failure "+s.index);
    exact(qualified.imported_type_audit.source,t.public_type_audit.source,"held type receipt original driver "+s.index);
    exact([qualified.imported_type_audit.original_subject_proof_recompilations,qualified.imported_type_audit.accepted_provider_source_invocations],[0,0],"no replay in held original type audit "+s.index);
    exact(qualified.original.printed_axioms.map(r=>r.declaration),t.audits,"complete held source audit order "+s.index);
    require(qualified.original.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"held source original standard axiom evidence "+s.index);
    require(!admissions.some(a=>a.index===s.index),"held source cannot enter provider list "+s.index);
    return{index:s.index,module:t.module,source:copy(t.source),object:copy(s.held_object),driver:copy(t.public_type_audit.source),required_public_types:t.public_type_audit.public_type_count,ordered_audits:copy(t.audits),source_receipt:member(folder+"/RECEIPT.json"),type_receipt:member(tf+"/RECEIPT.json"),qualified_receipt:member(folder+"/QUALIFIED_RECEIPT.json"),printed_source_axioms:copy(qualified.original.printed_axioms),original_run:copy(B.origin),disposition:copy(s),admitted:false,source_consumed:true,source_replay_authorized:false,qualification:"Original source PASS; imported type driver failure. Held outside provider authority; separate TYPE-ONLY qualification required."};
  });
  const sourceRejectedOnly=rejected.filter(s=>s.status==="SOURCE_REJECTED"||s.status==="SOURCE_TIMEOUT");
  exact({admitted:admissions.length,consumed:consumed.length,rejected:rejected.length,source_rejected:sourceRejectedOnly.length,held_source_objects:heldSourceObjects.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,public_types:admissions.reduce((n,r)=>n+r.public_types,0),ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),new_object_bytes:newBytes},B.actual_summary,"entire measured current observation partition without held-object admission");
  for(const admission of admissions)require(!union.providers.some(row=>row.module===admission.module||equal(row.source,admission.source)),"new current candidate disjoint from all205 qualified rows");
  const retainedHistories=Object.fromEntries(B.preserved_history_keys.map(key=>[key,copy(priorAdoption[key])]));
  exact([union.providers.length+admissions.length,ledger.count+consumed.length],[totalProviders,ids.length],"derive union205 successor and exact six-marker ledger");
  const prospectiveProviders=[...union.providers,...admissions];
  exact(prospectiveProviders.slice(0,205),union.providers,"all first205 complete rows remain literal");
  require(new Set(prospectiveProviders.map(r=>r.module)).size===prospectiveProviders.length,"no current qualified module replacement");
  exact(prospectiveProviders.reduce((n,r)=>n+r.object.bytes,0),116076432+newBytes,"derived prospective total original object bytes");
  return{schema:"P196_NATIVE39_ADOPTION_PREFLIGHT_CONTEXT_V1",status:"EXACT_ACTUAL_OBSERVATION_AND_LITERAL205_UNION_VALIDATED",audit,
    values,D,retained,plan,prior,ledger,priorAdoption,ratification38,union,unionAdoption,unionRatification,
    obs,native,refs,rb,admissions,consumed,uninvoked,rejected,unresolved,notEntered,states,selectedEvidence,
    heldSourceObjects,sourceRejectedOnly,newBytes,totalProviders,ids,retainedHistories,prospectiveProviders,
    complete_partition:obs.complete_batch,actual_adopter_invocations:0};
}


const NATIVE40_ADOPTION_BINDINGS={
  "schema": "P196_FINITE196_NATIVE40_ADOPTION_BINDINGS_V1",
  "status": "ACTUAL_ORIGINAL_EVIDENCE_BOUND_PENDING_ROOT_DISTINCT_REVIEW_AND_SOLE_ADOPTER_CALL",
  "plan": {
    "git_blob": "e73c467799ea086768771855473568dfa173ccbd",
    "bytes": 1022993,
    "sha256": "da37e5bc3747f6783c924dd1f3e7e5b10b2ea77e7bf11c56d5be273343e7fee9"
  },
  "observer": {
    "git_blob": "e4f70ce23b0c9017bef9495cd7ba3bb90aa9eb89",
    "bytes": 30537,
    "sha256": "54ac02429203073fbfaef3d58dc854a33c03ef7248628d18a7c7b6592cae27b2"
  },
  "observer_interface": {
    "git_blob": "4f22dd677e048392e596915c34c4db66ad2fe11e",
    "bytes": 10355,
    "sha256": "ad816ee70599350aeb37d263569e3d4696e3948256b68e952e4b269148a997d1"
  },
  "observer_peer": {
    "git_blob": "e597c0db404887c480d8470190287eed0a1cc098",
    "bytes": 2798,
    "sha256": "4bfeed8576d2a51c56bd1399963f325631ce8ee7064d0aa47f390f0c1e25d208"
  },
  "original_authority": {
    "providers": {
      "git_blob": "5c02bc85ea89d156b13a87a9adda8f4354e00a81",
      "bytes": 1022569,
      "sha256": "3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44"
    },
    "current": {
      "git_blob": "7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e",
      "bytes": 59061,
      "sha256": "ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103"
    },
    "adoption": {
      "git_blob": "8843d99bc6258ca00f6188f90d9ddbd5f164b9b7",
      "bytes": 168480,
      "sha256": "9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc"
    },
    "ratification": {
      "git_blob": "145036d268356df02364348933ddbc81fd285c4a",
      "bytes": 3110,
      "sha256": "05ff7619a70ef80882446906be8b7533527677b7c34837a8ccaaa42f0e4a6860"
    }
  },
  "historical_native39_source": {
    "git_blob": "1895784ad6bfb8515c5b91b0442c2087c771a0d8",
    "bytes": 561396,
    "sha256": "ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e"
  },
  "historical_native39_bindings": {
    "git_blob": "d59fe39ca0d948980ee66b32ef8cb084ef13438e",
    "bytes": 112826,
    "sha256": "6678b7da3adfe9785973849f3a481d04f4b9594b5a3608e287a25a95fd2dcc18"
  },
  "historical_native39_input_map": {
    "git_blob": "99682579cf3fb5a3741993d14e8fce1b9363ecc3",
    "bytes": 24315,
    "sha256": "891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f"
  },
  "retained_verifier": {
    "git_blob": "73b731028efbd2ed8cac8c6bfcaaeab9cb1fa4dc",
    "bytes": 550553,
    "sha256": "a6eb1e8f0e92006e84955e2a704c726fdc6f28310f48ea357c5b47aeeab88e13"
  },
  "original_provider_count": 208,
  "admission_base_provider_count": 208,
  "prior_exclusion_count": 1152,
  "prior_object_bytes": 119365528,
  "expected_counts": {
    "copied_providers": 208,
    "copied_object_bytes": 119365528,
    "new_sources": 7,
    "source_bytes": 98242,
    "drivers": 7,
    "driver_bytes": 15199,
    "public_types": 21,
    "ordered_audits": 21
  },
  "origin": {
    "run_id": 53283222991,
    "job_id": 165010515861,
    "head": "52cc9c558708c3f68c5a1841b88f9a7999f4ace4",
    "stage": "7682838b89f2602b32a89bb4a7a9ab6bec078575",
    "attempt": 1,
    "run_number": 1
  },
  "actual_evidence": {
    "custody": {
      "git_blob": "b60af44c83eddf155b57709ced31064d0f14bbfa",
      "bytes": 3236,
      "sha256": "60e02bc0d66751794033f39247c96e9d451e309a7880a7470db5adab45a7774d"
    },
    "original_log": {
      "git_blob": "89c13f68b9bd8066f24d6c51dd3361a89830446f",
      "bytes": 26961,
      "sha256": "71fccef8be1a512cc8af7e5b9405f4840b2b2b0ad9295adf8ef9bca4d8e387eb"
    },
    "physical_commit": "21a3275d58d249dbb09ac7310fb3fc93d1842d6f"
  },
  "actual_physical_checkpoint": {
    "commit": "21a3275d58d249dbb09ac7310fb3fc93d1842d6f",
    "tree": "da6afa643caf82380f62a52754f6617589206740",
    "parent": "e4245cb30282ac4222c38c4eabeb7dd871f68d10",
    "paths": 87
  },
  "actual_companion_checkpoint": {
    "commit": "e768108f306f24cd925a786567de0baed3019fa1",
    "tree": "669a11594462119769da74c6d29e9760e638d31b",
    "parent": "5594be769ef433851e08a68a1edff07da54a7b5e",
    "paths": 130
  },
  "companion_role_paths": {
    "custody": "research/checkpoints/494839-finite196-native40/ORIGINAL_CUSTODY.json",
    "member_readback": "research/checkpoints/494839-finite196-native40/FULL_MEMBER_READBACK.json",
    "observer_peer": "research/checkpoints/494839-finite196-native40/observer/ROOT_PEER.json",
    "observer_entry": "research/checkpoints/494839-finite196-native40/observer/ENTRY.json",
    "observation": "research/checkpoints/494839-finite196-native40/observer/RESULT.json",
    "observer_receipt": "research/checkpoints/494839-finite196-native40/observer/RECEIPT.json",
    "observer_source": "research/checkpoints/494839-finite196-native40/observer/OBSERVER.js",
    "plan": "research/checkpoints/494839-finite196-native40/observer/PLAN.json",
    "observer_interface": "research/checkpoints/494839-finite196-native40/observer/INTERFACE.json",
    "observer_input": "research/checkpoints/494839-finite196-native40/observer/INPUT.json"
  },
  "actual_member_prefix": "research/checkpoints/494839-finite196-native40/original/",
  "actual_metadata_prefix": "research/checkpoints/494839-finite196-native40/",
  "observer_execution": {
    "actual_observer_invocations": 1,
    "complete_results": 1,
    "valid_results": 1,
    "original_job_log_requests": 1
  },
  "current_native40_publication_history": {
    "status": "ACTUAL_ROOT_PUBLICATION_COMPLETE_ORIGINAL_RUN_TERMINAL",
    "publisher_invocations": 1,
    "actual_native_activations": 1,
    "activation_receipt": {
      "git_blob": "a8a0e44957f24b5342505a287fcdf67587955d65",
      "bytes": 2361,
      "sha256": "9729aa13bb63e530c048906947d28e13a935e6f64551b5ad884346d4703d3a6c"
    },
    "publisher_entry": {
      "git_blob": "730c787dcab523a89cbe7e179f0d5654dd832cfc",
      "bytes": 1828,
      "sha256": "b394b44fa81bcfd81c45d41c839c190b35bfd3c1e8818fc582e71296747f69d2"
    },
    "publication_result": {
      "git_blob": "27eb3e8268b79134429174fa4157ba85f7af5172",
      "bytes": 349,
      "sha256": "41b236f7b58aa14b67a77a7253d6f4ae5f990767285baca2c46a1b2698486a19"
    },
    "initial_stage_checkpoint": "7682838b89f2602b32a89bb4a7a9ab6bec078575",
    "initial_stage_readback": {
      "git_blob": "0125a3b7a109731c8a0bb3454e4c727e97bd2c6c",
      "bytes": 20885,
      "sha256": "6322a94615ff85df41ca1dce56abeda0f792f61bbb54caf74e49c2c9cc1e243f"
    },
    "actual_activation_parent": "7682838b89f2602b32a89bb4a7a9ab6bec078575",
    "actual_activation_head": "52cc9c558708c3f68c5a1841b88f9a7999f4ace4",
    "automatic_retry": false,
    "qualification": "Exact actual publisher entry, separate result and receipt; the original receipt remains an immutable precompletion snapshot. No publication or original endpoint is performed by this preparation."
  },
  "actual_complete_validation_preflight": {
    "status": "ACTUAL_COMPLETE_PINNED_VALIDATION_PASS",
    "checker": {
      "git_blob": "7f95d310cd158f7b22ca43396bb70e9f56bef589",
      "bytes": 22305,
      "sha256": "1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"
    },
    "input": {
      "git_blob": "2b9ef36ef90cc232afc9918c9526349d2194e813",
      "bytes": 115551,
      "sha256": "7e8b5788596eaf977f19e46afd342e73e10ff6cd9bddcacc9e1d08a661bfd220"
    },
    "workflow": {
      "git_blob": "8464b6617284b4b007d18e778c534be6a03b88b9",
      "bytes": 7220,
      "sha256": "24d312df0f174d50fce822965971ceb688359bfc5564fefc5aae8f26cdb18586"
    },
    "interface": {
      "git_blob": "24bb4dc57007a7f2e706a4c62545f68730eacaac",
      "bytes": 4232,
      "sha256": "27402ba5c6a6c8801773067bf4bc5a28d88a57dc27b9a2de527b66bf38942d75"
    },
    "result": {
      "git_blob": "199c1f65597a28b1a4834fe9bf07ecf37bbb9747",
      "bytes": 553505,
      "sha256": "01c989817d926a67f63f9f57115f14ee7df14f1d44d8220eb5e6e7b39fd16514"
    },
    "receipt": {
      "git_blob": "226a2dfaac09b91b74a105ffca7396a50a6acd53",
      "bytes": 2916,
      "sha256": "561083ad263134d2ad38b7a156daf1a456f4cdcd891bc79dd9b494642a5d56b9"
    },
    "exact_current_controller": {
      "git_blob": "8e5bc2d544e93a8efd6cd7454e5654e4315e53e9",
      "bytes": 948759,
      "sha256": "029d62c6946932aa3abddab5d711f23712d422008991a273486735a411c28454"
    },
    "exact_current_manifest": {
      "git_blob": "e92973210755d667e57138ba68d8311cb716a332",
      "bytes": 225707,
      "sha256": "8b4e02c06d58e12c7372a9ddb82a7fd2cedd48d89d3076dceec97436b28d9d7f"
    },
    "not_the_current_native_origin": true,
    "qualification": "Exact Root actual data-only result and receipt. Whole controller AST parsing and selected-function compilation are distinct from the native workflow bootstrap's whole-controller compile.",
    "require_evaluations": 3641,
    "predicate_sites": 788,
    "all_sites_visited": true,
    "whole_documents": 372,
    "whole_document_bytes": 46761034,
    "scope": {
      "whole_controller_AST_parse": true,
      "selected_exact_functions_compiled_and_executed": true,
      "whole_controller_compile": false,
      "controller_main": false,
      "Lean_source_or_driver": false,
      "provider_restore": false
    }
  },
  "actual_syntax_preflight": {
    "required": true,
    "enforced_by_current_workflow": {
      "git_blob": "ea820d0823186ea0730af1b72f499a257993e61f",
      "bytes": 3114,
      "sha256": "27965d323d20d808ffeac3d066f779b6b4bd4a885534950ab8f67a781ec81d85"
    },
    "complete_controller_AST_parse_before_module_entry": true,
    "complete_controller_compile_without_module_execution_before_module_entry": true,
    "current_native_execution_not_yet_observed": true,
    "qualification": "This is the required native-bootstrap behavior, not an actual current result. The separate data gate compiles only its selected-function AST."
  },
  "observer_static_review": {
    "checker": {
      "git_blob": "5da9029b37d867780368723a5b032fa2cd0eaa2f",
      "bytes": 10572,
      "sha256": "38b809769140ef5fd8000e7d2c5d75d08f0bfe406307ff3d3ce21f87681f29cd"
    },
    "input_map": {
      "git_blob": "73d893de1c75f6c6d04a112362ace02be57cca29",
      "bytes": 5903,
      "sha256": "79787a1d4fc43ab02625de813f7ceffb08ecdeb75efd34d96251c90fe52f68b8"
    },
    "checks": {
      "git_blob": "b8d5e0672f16e973fa28b99502ad8ee9594a7eaa",
      "bytes": 30480,
      "sha256": "eea624e70fa5d970935e5933c0d471429b5940eb09e3e9d6e4b83da3111911e7"
    }
  },
  "control_publisher": {
    "git_blob": "d837517a5de8e74f4b9c4822b3e8df7836cb1490",
    "bytes": 5163,
    "sha256": "0b16d9877c9d38dd91b1b1722a1eea5c1890cb3240d1d34f8895b6edd98f097a"
  },
  "actual_summary": {
    "admitted": 3,
    "consumed": 6,
    "rejected": 3,
    "source_rejected": 3,
    "held_source_objects": 0,
    "uninvoked": 1,
    "unresolved": 0,
    "no_source_entry": 0,
    "public_types": 6,
    "ordered_audits": 6,
    "new_object_bytes": 1238888
  },
  "derived_dimensions": {
    "providers": 211,
    "exclusions": 1158,
    "new_admissions": 3,
    "new_bytes": 1238888
  },
  "preserved_history_keys": [
    "prior_native32_observer_history",
    "prior_native33_zero_entry_history",
    "prior_native34_observer_execution",
    "prior_native34_ratification",
    "prior_native34_closed_routes",
    "prior_native34_data_adopter_history",
    "prior_native34_publication_history",
    "prior_native35_zero_entry_history",
    "prior_native36_zero_entry_history",
    "historical_native34_input",
    "prior_native37_observer_execution",
    "prior_native37_ratification",
    "prior_native37_closed_routes",
    "prior_native37_data_adopter_history",
    "prior_native37_publication_history",
    "prior_native37_complete_validation_preflight",
    "historical_native37_input",
    "historical_native37_input_map",
    "historical_native37_input_readback",
    "prior_native32_observer_execution",
    "prior_native32_ratification",
    "prior_native32_data_adopter_history",
    "prior_native32_publication_history",
    "prior_native31_observer_execution",
    "prior_native31_ratification",
    "prior_native31_data_adopter_history",
    "prior_native31_publication_history",
    "prior_native30_observer_execution",
    "prior_native30_ratification",
    "prior_native30_data_adopter_history",
    "prior_native30_publication_history",
    "prior_native29_observer_execution",
    "prior_native29_ratification",
    "prior_native29_data_adopter_history",
    "prior_native29_publication_history",
    "prior_native28_observer_execution",
    "prior_native28_ratification",
    "prior_native28_data_adopter_history",
    "prior_native28_publication_history",
    "prior_native27_observer_execution",
    "prior_native27_ratification",
    "prior_native27_data_adopter_history",
    "prior_native27_publication_history",
    "prior_native26_observer_execution",
    "prior_native26_ratification",
    "prior_native26_data_adopter_history",
    "prior_native26_publication_history",
    "prior_native24_observer_execution",
    "prior_native24_ratification",
    "prior_native24_data_adopter_history",
    "prior_native24_publication_history",
    "prior_native25_zero_entry_history",
    "prior_native23_observer_execution",
    "prior_native23_ratification",
    "prior_native23_publication_history",
    "prior_native22_observer_execution",
    "prior_native22_ratification",
    "prior_native21_observer_execution",
    "prior_native21_ratification",
    "prior_native20_observer_execution",
    "prior_native20_ratification",
    "prior_native19_observer_execution",
    "prior_native19_ratification",
    "prior_native18_observer_execution",
    "prior_native18_ratification",
    "prior_native17_observer_execution",
    "prior_native17_ratification",
    "prior_native16_observer_execution",
    "prior_native16_observer_error_history",
    "prior_native16_ratification",
    "prior_native12_adoption",
    "prior_held_base_safety_adoption",
    "historical_native11_pre_entry",
    "prior_actual203",
    "prior_current1146",
    "prior_native38_adoption",
    "prior_native38_ratification",
    "prior_native38_observer_execution",
    "prior_native38_observer_result",
    "prior_native38_actual_observer_receipt",
    "prior_native38_data_adopter_history",
    "prior_native38_publication_history",
    "prior_native38_complete_validation_preflight",
    "prior_native38_syntax_only_preflight",
    "prior_native38_closed_routes",
    "historical_native38_source",
    "historical_native38_bindings",
    "historical_native38_input_map",
    "prior_actual205",
    "prior_held_type_adoption",
    "prior_held_type_ratification",
    "prior_held_type_actual_receipt",
    "prior_held_type_actual_entry",
    "prior_held_type_actual_result",
    "prior_held_type_peer",
    "prior_held_type_postcheck",
    "prior_held_type_observer_history",
    "prior_held_type_ratification_record",
    "prior_provider_scopes_unchanged"
  ],
  "records": {
    "prior_ratification": {
      "schema": "P196_ROOT_ACTUAL208_AUTHORITY_RATIFICATION_V1",
      "status": "ROOT_RATIFIED_ACTUAL39_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL205",
      "actual_authority": {
        "providers": {
          "git_blob": "5c02bc85ea89d156b13a87a9adda8f4354e00a81",
          "bytes": 1022569,
          "sha256": "3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44"
        },
        "current": {
          "git_blob": "7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e",
          "bytes": 59061,
          "sha256": "ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103"
        },
        "adoption": {
          "git_blob": "8843d99bc6258ca00f6188f90d9ddbd5f164b9b7",
          "bytes": 168480,
          "sha256": "9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc"
        }
      },
      "prior_actual205": {
        "providers": {
          "git_blob": "f32a4bcb3fe4a89da63acf9a2549e3c75b73025e",
          "bytes": 1006054,
          "sha256": "a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1"
        },
        "current": {
          "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
          "bytes": 61108,
          "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
        },
        "adoption": {
          "git_blob": "37c3df9a24fc0458a585657f88404e9e1859115b",
          "bytes": 166837,
          "sha256": "3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe"
        },
        "ratification": {
          "git_blob": "321e5ec02bb23b2536c6dfbe8f1d014714c1d727",
          "bytes": 2337,
          "sha256": "9fffac6d6e5f314f4a448e6a180fa4d063d4ee36b3db67057427bb0c3b881b4b"
        }
      },
      "original_runtime203": {
        "git_blob": "85805ef99f6c52c04b476dd08aebe3edbec3b36a",
        "bytes": 969994,
        "sha256": "52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b"
      },
      "actual_observer_result": {
        "git_blob": "f713c86235ea3ad0f1d38f6972f5d5f16be52e1f",
        "bytes": 96648,
        "sha256": "d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0"
      },
      "actual_adopter_entry": {
        "git_blob": "b597c7a31f0448337f86b14f45d2128fecf86619",
        "bytes": 1939,
        "sha256": "23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad"
      },
      "actual_adopter_result": {
        "git_blob": "096278af827dc2cface6971f1a218404ddf6199b",
        "bytes": 2788723,
        "sha256": "9a0f494458d30ae663a291dca99cf863ee4b6343c9daba4735f52f66e74a55f7"
      },
      "actual_adopter_receipt": {
        "git_blob": "048989df316e58a1756ade2fd81563e79a0920db",
        "bytes": 2568,
        "sha256": "06eced9c4d37696b710ca718a5bca2bcc3a7ad66af847287ee38b3b3805f3c76"
      },
      "postcheck": {
        "git_blob": "08e643da1e9bc377827f431467da48ddf7ca5812",
        "bytes": 2014,
        "sha256": "624e8871d506b369b8bd96aff94bdf6b74cb6ac4f63970c9c8d2f474bfcb3442"
      },
      "providers": 208,
      "total_object_bytes": 119365528,
      "current_source_exclusions": 1152,
      "new_admissions": 3,
      "new_consumptions": 6,
      "first205_complete_rows_literal": true,
      "failed_sources_not_admitted": true,
      "all_original_execution_provenance_retained": true,
      "original196": "OPEN",
      "unrestricted_original_all_N_DFA": "OPEN",
      "no_original_endpoint_or_compiler_replay": true
    },
    "prior_adopter_entry": {
      "schema": "P196_ROOT_NATIVE39_DATA_ADOPTER_ENTRY_V1",
      "status": "ENTERING_EXACT_CURRENT_DATA_ADOPTER_ONCE",
      "source": {
        "git_blob": "1895784ad6bfb8515c5b91b0442c2087c771a0d8",
        "bytes": 561396,
        "sha256": "ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e"
      },
      "bindings": {
        "git_blob": "d59fe39ca0d948980ee66b32ef8cb084ef13438e",
        "bytes": 112826,
        "sha256": "6678b7da3adfe9785973849f3a481d04f4b9594b5a3608e287a25a95fd2dcc18"
      },
      "input_map": {
        "git_blob": "99682579cf3fb5a3741993d14e8fce1b9363ecc3",
        "bytes": 24315,
        "sha256": "891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f"
      },
      "interface": {
        "git_blob": "01cae16e54c37a25b453df052b1c43e9b73ef7b9",
        "bytes": 10042,
        "sha256": "244051c6ffd9e39e0cf4c6e22a2a20f4058e05c73cf64153fb4f1c26d598ec81"
      },
      "root_peer": {
        "git_blob": "6d912de0c3bcd7106ea42988da5572f13c6bb104",
        "bytes": 3665,
        "sha256": "07e8f4b2fc873acf31acd5626c9ac3d0fd17af7160140742c8a7af599f424c41"
      },
      "actual_observer_result": {
        "git_blob": "f713c86235ea3ad0f1d38f6972f5d5f16be52e1f",
        "bytes": 96648,
        "sha256": "d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0"
      },
      "actual_union_providers": {
        "git_blob": "f32a4bcb3fe4a89da63acf9a2549e3c75b73025e",
        "bytes": 1006054,
        "sha256": "a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1"
      },
      "current1146": {
        "git_blob": "5e01cfc0a9f8335d6414dcf6a089ade442c024dc",
        "bytes": 61108,
        "sha256": "4d536fbd23329e5383f4a6f21f8c32c15326d6cf145c7ef2566c9386dcc1518d"
      },
      "original_runtime_providers": {
        "git_blob": "85805ef99f6c52c04b476dd08aebe3edbec3b36a",
        "bytes": 969994,
        "sha256": "52f51e4f46268dac992bdc12f5b0cc8ba65a3792ecb8980b311f7c16ffcb113b"
      },
      "invocation_number": 1,
      "automatic_retry_allowed": false,
      "source_or_type_compilation": 0,
      "original_endpoint_requests": 0
    },
    "prior_adopter_receipt": {
      "schema": "P196_ROOT_NATIVE39_DATA_ADOPTER_RECEIPT_V1",
      "status": "ACTUAL_DATA_ADOPTER_COMPLETED_ONCE_DOCUMENTS_VERIFIED",
      "source": {
        "git_blob": "1895784ad6bfb8515c5b91b0442c2087c771a0d8",
        "bytes": 561396,
        "sha256": "ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e"
      },
      "input_map": {
        "git_blob": "99682579cf3fb5a3741993d14e8fce1b9363ecc3",
        "bytes": 24315,
        "sha256": "891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f"
      },
      "entry": {
        "git_blob": "b597c7a31f0448337f86b14f45d2128fecf86619",
        "bytes": 1939,
        "sha256": "23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad"
      },
      "result": {
        "git_blob": "096278af827dc2cface6971f1a218404ddf6199b",
        "bytes": 2788723,
        "sha256": "9a0f494458d30ae663a291dca99cf863ee4b6343c9daba4735f52f66e74a55f7"
      },
      "root_peer": {
        "git_blob": "6d912de0c3bcd7106ea42988da5572f13c6bb104",
        "bytes": 3665,
        "sha256": "07e8f4b2fc873acf31acd5626c9ac3d0fd17af7160140742c8a7af599f424c41"
      },
      "postcheck": {
        "git_blob": "08e643da1e9bc377827f431467da48ddf7ca5812",
        "bytes": 2014,
        "sha256": "624e8871d506b369b8bd96aff94bdf6b74cb6ac4f63970c9c8d2f474bfcb3442"
      },
      "documents": {
        "adoption": {
          "git_blob": "8843d99bc6258ca00f6188f90d9ddbd5f164b9b7",
          "bytes": 168480,
          "sha256": "9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc"
        },
        "current": {
          "git_blob": "7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e",
          "bytes": 59061,
          "sha256": "ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103"
        },
        "providers": {
          "git_blob": "5c02bc85ea89d156b13a87a9adda8f4354e00a81",
          "bytes": 1022569,
          "sha256": "3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44"
        }
      },
      "counts": {
        "original_runtime_providers": 203,
        "prior_providers": 205,
        "admitted": 3,
        "providers": 208,
        "entered": 6,
        "rejected": 3,
        "source_rejected": 3,
        "held_source_objects": 0,
        "held_source_object_bytes": 0,
        "uninvoked": 0,
        "unresolved": 0,
        "no_source_entry": 0,
        "exclusions": 1152,
        "new_public_types": 5,
        "new_ordered_audits": 5,
        "total_object_bytes": 119365528,
        "held_source_consumption_delta": 0
      },
      "validation": {
        "current_comparisons": 1429,
        "current_findings": [],
        "retained_native38_complete_validation": true
      },
      "actual_data_adopter_invocations": 1,
      "observer_native_source_type_original_endpoint_replays": 0,
      "automatic_retry_allowed": false
    },
    "prior_adopter_peer": {
      "schema": "P196_ROOT_NATIVE39_DATA_ADOPTER_PEER_V1",
      "status": "CLOSED_DATA_ADOPTER_PREPARATION_REVIEW_PENDING_SINGLE_ENTRY",
      "subject": {
        "source": {
          "git_blob": "1895784ad6bfb8515c5b91b0442c2087c771a0d8",
          "bytes": 561396,
          "sha256": "ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e"
        },
        "bindings": {
          "git_blob": "d59fe39ca0d948980ee66b32ef8cb084ef13438e",
          "bytes": 112826,
          "sha256": "6678b7da3adfe9785973849f3a481d04f4b9594b5a3608e287a25a95fd2dcc18"
        },
        "input_map": {
          "git_blob": "99682579cf3fb5a3741993d14e8fce1b9363ecc3",
          "bytes": 24315,
          "sha256": "891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f"
        }
      },
      "exact_static_result": {
        "git_blob": "74df5681219b1ccd046380e7354e69d0dd4687f8",
        "bytes": 201624,
        "sha256": "397ad13e1d01be3b29563ac3ad4f2ae9cb46db23535e0c3579306cdc2c1ac78d"
      },
      "static_comparisons": 1813,
      "root_checks": [
        {
          "name": "exact1813_static_result",
          "ok": true
        },
        {
          "name": "static_findings",
          "ok": true
        },
        {
          "name": "source_interface",
          "ok": true
        },
        {
          "name": "bindings_interface",
          "ok": true
        },
        {
          "name": "inputmap_interface",
          "ok": true
        },
        {
          "name": "actual_observer_result",
          "ok": true
        },
        {
          "name": "actual_observer_entry",
          "ok": true
        },
        {
          "name": "actual_observer_receipt",
          "ok": true
        },
        {
          "name": "original_source_dispositions",
          "ok": true
        },
        {
          "name": "actual205_base",
          "ok": true
        },
        {
          "name": "actual205_ratification",
          "ok": true
        },
        {
          "name": "original203_runtime_retained",
          "ok": true
        },
        {
          "name": "prior1146_ledger",
          "ok": true
        },
        {
          "name": "prospective_only_before_entry",
          "ok": true
        },
        {
          "name": "static_did_not_build",
          "ok": true
        },
        {
          "name": "whole105_input_map",
          "ok": true
        },
        {
          "name": "all_current_source_states_consumed",
          "ok": true
        }
      ],
      "root_comparisons": 17,
      "comparison_count": 1830,
      "distinct_205_union_review": {
        "git_blob": "27a695e0bb39604d45f1ced68b03659b1f3252d2",
        "bytes": 23702,
        "sha256": "5bdf5dd4cda9fa068da5c2874573206a81fd601303d3d559e695a986726c288b"
      },
      "actual_observer_result": {
        "git_blob": "f713c86235ea3ad0f1d38f6972f5d5f16be52e1f",
        "bytes": 96648,
        "sha256": "d761377003c670703f063fabb2b0ad7c40cb74f896db4649cb348fc4736abcb0"
      },
      "actual_base_authority": {
        "providers": {
          "git_blob": "f32a4bcb3fe4a89da63acf9a2549e3c75b73025e",
          "bytes": 1006054,
          "sha256": "a88a23d1cfccf2cef0c08ca3985af76d43a372e31e6a335cf5b3da83325e08e1"
        },
        "adoption": {
          "git_blob": "37c3df9a24fc0458a585657f88404e9e1859115b",
          "bytes": 166837,
          "sha256": "3ed669b87467bb19c0bcff771a2d26628b9092aaf5e28c0fb08ff02051804fbe"
        },
        "ratification": {
          "git_blob": "321e5ec02bb23b2536c6dfbe8f1d014714c1d727",
          "bytes": 2337,
          "sha256": "9fffac6d6e5f314f4a448e6a180fa4d063d4ee36b3db67057427bb0c3b881b4b"
        },
        "receipt": {
          "git_blob": "fb052d169b5765891a0f200b3810a2e3ee8c8b2c",
          "bytes": 1949,
          "sha256": "01388839db62b684b6392d72fbbcac75ae75499ab55e4b432675a53480b11a2e"
        },
        "providers_count": 205,
        "current_pin_unchanged": true,
        "total_object_bytes": 116076432
      },
      "findings": [],
      "execution": {
        "adopter": 0,
        "observer": 0,
        "native": 0,
        "source": 0,
        "type": 0,
        "original_endpoint": 0
      }
    },
    "prior_adopter_postcheck": {
      "schema": "P196_ROOT_NATIVE39_ACTUAL_ADOPTER_POSTCHECK_V1",
      "entry": {
        "git_blob": "b597c7a31f0448337f86b14f45d2128fecf86619",
        "bytes": 1939,
        "sha256": "23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad"
      },
      "result": {
        "git_blob": "096278af827dc2cface6971f1a218404ddf6199b",
        "bytes": 2788723,
        "sha256": "9a0f494458d30ae663a291dca99cf863ee4b6343c9daba4735f52f66e74a55f7"
      },
      "comparisons": 21,
      "checks": [
        {
          "name": "result.status",
          "ok": true
        },
        {
          "name": "result.validation_findings",
          "ok": true
        },
        {
          "name": "first205_complete_rows",
          "ok": true
        },
        {
          "name": "provider_count",
          "ok": true
        },
        {
          "name": "object_bytes",
          "ok": true
        },
        {
          "name": "appended_exact3_modules",
          "ok": true
        },
        {
          "name": "appended_exact3_sources",
          "ok": true
        },
        {
          "name": "appended_exact3_objects",
          "ok": true
        },
        {
          "name": "current_count",
          "ok": true
        },
        {
          "name": "current_only_six_consumptions",
          "ok": true
        },
        {
          "name": "six_original_identities",
          "ok": true
        },
        {
          "name": "all_old_sources_consumed",
          "ok": true
        },
        {
          "name": "all_seven_fresh_sources_unentered",
          "ok": true
        },
        {
          "name": "no_native_source_type_or_original_entry",
          "ok": true
        },
        {
          "name": "provider_original203_retained",
          "ok": true
        },
        {
          "name": "provider_actual205_retained",
          "ok": true
        },
        {
          "name": "provider_adoption_link",
          "ok": true
        },
        {
          "name": "provider_current1152_link",
          "ok": true
        },
        {
          "name": "whole_document.adoption",
          "ok": true
        },
        {
          "name": "whole_document.current",
          "ok": true
        },
        {
          "name": "whole_document.providers",
          "ok": true
        }
      ],
      "findings": [],
      "actual_builder_invocations": 1
    },
    "observer_peer": {
      "schema": "P196_ROOT_NATIVE40_BOUND_OBSERVER_PEER_V1",
      "status": "CLOSED_BOUND_OBSERVER_CURRENT_EVIDENCE_REVIEW",
      "subject": {
        "source": {
          "git_blob": "e4f70ce23b0c9017bef9495cd7ba3bb90aa9eb89",
          "bytes": 30537,
          "sha256": "54ac02429203073fbfaef3d58dc854a33c03ef7248628d18a7c7b6592cae27b2"
        },
        "plan": {
          "git_blob": "e73c467799ea086768771855473568dfa173ccbd",
          "bytes": 1022993,
          "sha256": "da37e5bc3747f6783c924dd1f3e7e5b10b2ea77e7bf11c56d5be273343e7fee9"
        },
        "input": {
          "git_blob": "2da64b38d70ab87641c1399fa9561288afd453c8",
          "bytes": 42644,
          "sha256": "7e9b3e9559a3091b880440f56732dca46167a043be32b932ff483a654562de0b"
        }
      },
      "static_checker": {
        "git_blob": "5da9029b37d867780368723a5b032fa2cd0eaa2f",
        "bytes": 10572,
        "sha256": "38b809769140ef5fd8000e7d2c5d75d08f0bfe406307ff3d3ce21f87681f29cd"
      },
      "static_input_map": {
        "git_blob": "73d893de1c75f6c6d04a112362ace02be57cca29",
        "bytes": 5903,
        "sha256": "79787a1d4fc43ab02625de813f7ceffb08ecdeb75efd34d96251c90fe52f68b8"
      },
      "exact_reproduced_checks": {
        "git_blob": "b8d5e0672f16e973fa28b99502ad8ee9594a7eaa",
        "bytes": 30480,
        "sha256": "eea624e70fa5d970935e5933c0d471429b5940eb09e3e9d6e4b83da3111911e7"
      },
      "static_comparisons": 343,
      "root_checks": [
        {
          "name": "root_whole343_reproduction",
          "ok": true
        },
        {
          "name": "root_actual_custody_pin",
          "ok": true
        },
        {
          "name": "root_original_run_identity",
          "ok": true
        },
        {
          "name": "root_original_result_pin",
          "ok": true
        },
        {
          "name": "root_all72_physical_members",
          "ok": true
        }
      ],
      "source_plan_inverse": {
        "git_blob": "2580d1ac52cc981a07239927cffc2bd59a08eec4",
        "bytes": 28136,
        "sha256": "861aded5ee457ba9db029e9e3c7969e6fdfb71e42227a6d4ecb7f4bacc1f1dcf"
      },
      "prior_unbound_root_review": {
        "checks_git_blob": "b05b601e893db79c86d010e8eaab64ec57e3e85b",
        "comparisons": 306,
        "findings": [],
        "performed_before_shared_cache_reset": true
      },
      "actual_custody": {
        "git_blob": "b60af44c83eddf155b57709ced31064d0f14bbfa",
        "bytes": 3236,
        "sha256": "60e02bc0d66751794033f39247c96e9d451e309a7880a7470db5adab45a7774d"
      },
      "whole_member_readback": {
        "git_blob": "b75c8d32a28b2269d11cc9cddea1d73b37a6087a",
        "bytes": 24215,
        "sha256": "46d33fee2146292cec45fb53dce497e7ba571defde06fb5b0b7edcc410e4804f"
      },
      "physical_checkpoint": "21a3275d58d249dbb09ac7310fb3fc93d1842d6f",
      "member_count": 72,
      "member_bytes": 2035461,
      "pre_entry_all_members_rehydrated": true,
      "comparison_count": 348,
      "findings": [],
      "execution": {
        "observer": 0,
        "source_compiler": 0,
        "type_compiler": 0,
        "original_endpoint": 0
      }
    },
    "observer_entry": {
      "schema": "P196_ROOT_NATIVE40_OBSERVER_ENTRY_V1",
      "status": "ROOT_AUTHORIZED_SINGLE_PURE_CURRENT_BYTE_OBSERVATION",
      "source": {
        "git_blob": "e4f70ce23b0c9017bef9495cd7ba3bb90aa9eb89",
        "bytes": 30537,
        "sha256": "54ac02429203073fbfaef3d58dc854a33c03ef7248628d18a7c7b6592cae27b2"
      },
      "plan": {
        "git_blob": "e73c467799ea086768771855473568dfa173ccbd",
        "bytes": 1022993,
        "sha256": "da37e5bc3747f6783c924dd1f3e7e5b10b2ea77e7bf11c56d5be273343e7fee9"
      },
      "input": {
        "git_blob": "2da64b38d70ab87641c1399fa9561288afd453c8",
        "bytes": 42644,
        "sha256": "7e9b3e9559a3091b880440f56732dca46167a043be32b932ff483a654562de0b"
      },
      "peer": {
        "git_blob": "e597c0db404887c480d8470190287eed0a1cc098",
        "bytes": 2798,
        "sha256": "4bfeed8576d2a51c56bd1399963f325631ce8ee7064d0aa47f390f0c1e25d208"
      },
      "origin": {
        "run_id": 53283222991,
        "job_id": 165010515861,
        "head": "52cc9c558708c3f68c5a1841b88f9a7999f4ace4"
      },
      "current_member_count": 72,
      "current_member_bytes": 2035461,
      "readMember": "Only the complete hash-verified immutable current inventory members already held in the Root cache; no endpoint access.",
      "authorized_observer_invocations": 1,
      "automatic_retry_allowed": false,
      "source_or_type_or_provider_compiler_invocations_authorized": 0
    },
    "observer_receipt": {
      "schema": "P196_ROOT_NATIVE40_ACTUAL_OBSERVER_RECEIPT_V1",
      "status": "ACTUAL_ORIGINAL_OBSERVER_COMPLETE_NO_ADMISSION_YET",
      "entry": {
        "git_blob": "dc27c7ee325387b3f98abf3f99c0002aaf946d0a",
        "bytes": 1315,
        "sha256": "f49c1f61f341684a716b43f582a40063847f3ecb21847eb4b7aebe56f8aa9a97"
      },
      "source": {
        "git_blob": "e4f70ce23b0c9017bef9495cd7ba3bb90aa9eb89",
        "bytes": 30537,
        "sha256": "54ac02429203073fbfaef3d58dc854a33c03ef7248628d18a7c7b6592cae27b2"
      },
      "plan": {
        "git_blob": "e73c467799ea086768771855473568dfa173ccbd",
        "bytes": 1022993,
        "sha256": "da37e5bc3747f6783c924dd1f3e7e5b10b2ea77e7bf11c56d5be273343e7fee9"
      },
      "input": {
        "git_blob": "2da64b38d70ab87641c1399fa9561288afd453c8",
        "bytes": 42644,
        "sha256": "7e9b3e9559a3091b880440f56732dca46167a043be32b932ff483a654562de0b"
      },
      "peer": {
        "git_blob": "e597c0db404887c480d8470190287eed0a1cc098",
        "bytes": 2798,
        "sha256": "4bfeed8576d2a51c56bd1399963f325631ce8ee7064d0aa47f390f0c1e25d208"
      },
      "result": {
        "git_blob": "ebd40e9b9b7684f8f64ef842c79088ce66d51990",
        "bytes": 98346,
        "sha256": "ac1ba58a305f82d026836e3890154a943f55add605fb0032eba5505205da4984"
      },
      "actual_observer_invocations": 1,
      "comparisons": 929,
      "findings": [],
      "complete_batch": true,
      "all_current_members_read": true,
      "current_member_count": 72,
      "admitted_candidates": 3,
      "public_types": 6,
      "ordered_audits": 6,
      "prior_provider_recompilations": 0,
      "original_endpoint_requests": 0,
      "adopter_invocations": 0,
      "current_authority": "actual208/current1152 until Root adoption"
    },
    "current_publication_entry": {
      "schema": "P196_ROOT_NATIVE40_NATIVE_PUBLICATION_ENTRY_V1",
      "status": "ROOT_AUTHORIZED_ONE_FIXED_BATCH_PUBLICATION",
      "stage_commit": "7682838b89f2602b32a89bb4a7a9ab6bec078575",
      "stage_readback": {
        "git_blob": "0125a3b7a109731c8a0bb3454e4c727e97bd2c6c",
        "bytes": 20885,
        "sha256": "6322a94615ff85df41ca1dce56abeda0f792f61bbb54caf74e49c2c9cc1e243f"
      },
      "publisher": {
        "git_blob": "d837517a5de8e74f4b9c4822b3e8df7836cb1490",
        "bytes": 5163,
        "sha256": "0b16d9877c9d38dd91b1b1722a1eea5c1890cb3240d1d34f8895b6edd98f097a"
      },
      "controller": {
        "git_blob": "8e5bc2d544e93a8efd6cd7454e5654e4315e53e9",
        "bytes": 948759,
        "sha256": "029d62c6946932aa3abddab5d711f23712d422008991a273486735a411c28454"
      },
      "manifest": {
        "git_blob": "e92973210755d667e57138ba68d8311cb716a332",
        "bytes": 225707,
        "sha256": "8b4e02c06d58e12c7372a9ddb82a7fd2cedd48d89d3076dceec97436b28d9d7f"
      },
      "workflow": {
        "git_blob": "ea820d0823186ea0730af1b72f499a257993e61f",
        "bytes": 3114,
        "sha256": "27965d323d20d808ffeac3d066f779b6b4bd4a885534950ab8f67a781ec81d85"
      },
      "peer": {
        "git_blob": "648479d109101f588bbf6dd26e5dcab04ed423e7",
        "bytes": 3117,
        "sha256": "662dbda2f14323661ad3838a81448c2e0a3219e9f6230b5d8e424ba365ea22c7"
      },
      "release": {
        "git_blob": "728ae92a25700e6e341ac34783afac4f70a8038f",
        "bytes": 2832,
        "sha256": "938acef75a75779ec85425b8aaecec9a9b3be9e7e610e327e749f58206277a2c"
      },
      "actual_data_gate": {
        "git_blob": "226a2dfaac09b91b74a105ffca7396a50a6acd53",
        "bytes": 2916,
        "sha256": "561083ad263134d2ad38b7a156daf1a456f4cdcd891bc79dd9b494642a5d56b9"
      },
      "source_count": 7,
      "complete_public_type_count": 21,
      "ordered_audit_count": 21,
      "automatic_retry_allowed": false,
      "prior_provider_compiler_invocations_authorized": 0
    },
    "current_publication_receipt": {
      "schema": "P196_ROOT_NATIVE40_PUBLICATION_RECEIPT_V1",
      "status": "ORIGINAL_NATIVE40_ENTERED_RESULTS_PENDING",
      "entry": {
        "git_blob": "730c787dcab523a89cbe7e179f0d5654dd832cfc",
        "bytes": 1828,
        "sha256": "b394b44fa81bcfd81c45d41c839c190b35bfd3c1e8818fc582e71296747f69d2"
      },
      "publisher": {
        "git_blob": "d837517a5de8e74f4b9c4822b3e8df7836cb1490",
        "bytes": 5163,
        "sha256": "0b16d9877c9d38dd91b1b1722a1eea5c1890cb3240d1d34f8895b6edd98f097a"
      },
      "result": {
        "git_blob": "27eb3e8268b79134429174fa4157ba85f7af5172",
        "bytes": 349,
        "sha256": "41b236f7b58aa14b67a77a7253d6f4ae5f990767285baca2c46a1b2698486a19"
      },
      "stage_commit": "7682838b89f2602b32a89bb4a7a9ab6bec078575",
      "stage_readback": {
        "git_blob": "0125a3b7a109731c8a0bb3454e4c727e97bd2c6c",
        "bytes": 20885,
        "sha256": "6322a94615ff85df41ca1dce56abeda0f792f61bbb54caf74e49c2c9cc1e243f"
      },
      "origin": {
        "run_id": 53283222991,
        "job_id": 165010515861,
        "head": "52cc9c558708c3f68c5a1841b88f9a7999f4ace4",
        "attempt": 1,
        "run_number": 1
      },
      "activation": {
        "git_blob": "ebe63f7139c51938f739dbfb43f90e2052c84771",
        "bytes": 1247,
        "sha256": "0a370051c45d2c73eaed1b30794d33e0b0add2a4a1014b8c337904f457df78ab"
      },
      "controller": {
        "git_blob": "8e5bc2d544e93a8efd6cd7454e5654e4315e53e9",
        "bytes": 948759,
        "sha256": "029d62c6946932aa3abddab5d711f23712d422008991a273486735a411c28454"
      },
      "manifest": {
        "git_blob": "e92973210755d667e57138ba68d8311cb716a332",
        "bytes": 225707,
        "sha256": "8b4e02c06d58e12c7372a9ddb82a7fd2cedd48d89d3076dceec97436b28d9d7f"
      },
      "workflow": {
        "git_blob": "ea820d0823186ea0730af1b72f499a257993e61f",
        "bytes": 3114,
        "sha256": "27965d323d20d808ffeac3d066f779b6b4bd4a885534950ab8f67a781ec81d85"
      },
      "peer": {
        "git_blob": "648479d109101f588bbf6dd26e5dcab04ed423e7",
        "bytes": 3117,
        "sha256": "662dbda2f14323661ad3838a81448c2e0a3219e9f6230b5d8e424ba365ea22c7"
      },
      "release": {
        "git_blob": "728ae92a25700e6e341ac34783afac4f70a8038f",
        "bytes": 2832,
        "sha256": "938acef75a75779ec85425b8aaecec9a9b3be9e7e610e327e749f58206277a2c"
      },
      "automatic_retry_allowed": false,
      "original_log_requests": 0,
      "observer_invocations": 0,
      "adopter_invocations": 0,
      "authority": "actual208/current1152 unchanged pending original outcomes"
    },
    "current_publication_result": {
      "parent": "7682838b89f2602b32a89bb4a7a9ab6bec078575",
      "commit": "52cc9c558708c3f68c5a1841b88f9a7999f4ace4",
      "activation": {
        "git_blob": "ebe63f7139c51938f739dbfb43f90e2052c84771",
        "bytes": 1247,
        "sha256": "0a370051c45d2c73eaed1b30794d33e0b0add2a4a1014b8c337904f457df78ab"
      },
      "checks": 6,
      "ref": {
        "success": true
      }
    },
    "current_release": {
      "schema": "P196_ROOT_FINITE196_NATIVE40_RELEASE_V1",
      "status": "ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH",
      "controller": {
        "git_blob": "8e5bc2d544e93a8efd6cd7454e5654e4315e53e9",
        "bytes": 948759,
        "sha256": "029d62c6946932aa3abddab5d711f23712d422008991a273486735a411c28454"
      },
      "manifest": {
        "git_blob": "e92973210755d667e57138ba68d8311cb716a332",
        "bytes": 225707,
        "sha256": "8b4e02c06d58e12c7372a9ddb82a7fd2cedd48d89d3076dceec97436b28d9d7f"
      },
      "workflow": {
        "git_blob": "ea820d0823186ea0730af1b72f499a257993e61f",
        "bytes": 3114,
        "sha256": "27965d323d20d808ffeac3d066f779b6b4bd4a885534950ab8f67a781ec81d85"
      },
      "peer": {
        "git_blob": "648479d109101f588bbf6dd26e5dcab04ed423e7",
        "bytes": 3117,
        "sha256": "662dbda2f14323661ad3838a81448c2e0a3219e9f6230b5d8e424ba365ea22c7"
      },
      "publisher": {
        "git_blob": "d837517a5de8e74f4b9c4822b3e8df7836cb1490",
        "bytes": 5163,
        "sha256": "0b16d9877c9d38dd91b1b1722a1eea5c1890cb3240d1d34f8895b6edd98f097a"
      },
      "actual_data_gate": {
        "git_blob": "226a2dfaac09b91b74a105ffca7396a50a6acd53",
        "bytes": 2916,
        "sha256": "561083ad263134d2ad38b7a156daf1a456f4cdcd891bc79dd9b494642a5d56b9"
      },
      "current_authority": {
        "providers": {
          "git_blob": "5c02bc85ea89d156b13a87a9adda8f4354e00a81",
          "bytes": 1022569,
          "sha256": "3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44"
        },
        "current": {
          "git_blob": "7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e",
          "bytes": 59061,
          "sha256": "ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103"
        },
        "adoption": {
          "git_blob": "8843d99bc6258ca00f6188f90d9ddbd5f164b9b7",
          "bytes": 168480,
          "sha256": "9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc"
        },
        "ratification": {
          "git_blob": "145036d268356df02364348933ddbc81fd285c4a",
          "bytes": 3110,
          "sha256": "05ff7619a70ef80882446906be8b7533527677b7c34837a8ccaaa42f0e4a6860"
        }
      },
      "source_count": 7,
      "public_type_count": 21,
      "ordered_audit_count": 21,
      "source_invocations_authorized": 7,
      "prior_provider_compiler_invocations_authorized": 0,
      "automatic_retry_allowed": false,
      "source_order": [
        "P196.OriginalMotifScalarCoreProjection",
        "P196.OriginalMotifScalarCoreMiddlePacket",
        "P196.OriginalMotifScalarLeftStockPositive",
        "P196.OriginalMotifScalarPrefixStrip",
        "P196.OriginalMotifScalarPrefixMinimal",
        "P196.OriginalMotifScalarProductiveEscape",
        "P196.OriginalMotifScalarSuffixCycleCountermodel"
      ],
      "scope": "One original fixed-source Lean4.19 batch. Source failure or dependency blocking is recorded without silent retries or admission. Unchanged original P196 definitions/checker.",
      "original196": "OPEN",
      "unrestricted_all_N_DFA": "OPEN"
    },
    "current_control_peer": {
      "schema": "P196_ROOT_FINITE196_NATIVE40_CONTROL_PEER_V1",
      "status": "CLOSED_COMPACT_FINITE196_NATIVE40_CONTROL",
      "reviewer": "Root494839",
      "subject": {
        "controller": {
          "git_blob": "8e5bc2d544e93a8efd6cd7454e5654e4315e53e9",
          "bytes": 948759,
          "sha256": "029d62c6946932aa3abddab5d711f23712d422008991a273486735a411c28454"
        },
        "manifest": {
          "git_blob": "e92973210755d667e57138ba68d8311cb716a332",
          "bytes": 225707,
          "sha256": "8b4e02c06d58e12c7372a9ddb82a7fd2cedd48d89d3076dceec97436b28d9d7f"
        },
        "workflow": {
          "git_blob": "ea820d0823186ea0730af1b72f499a257993e61f",
          "bytes": 3114,
          "sha256": "27965d323d20d808ffeac3d066f779b6b4bd4a885534950ab8f67a781ec81d85"
        },
        "publisher": {
          "git_blob": "d837517a5de8e74f4b9c4822b3e8df7836cb1490",
          "bytes": 5163,
          "sha256": "0b16d9877c9d38dd91b1b1722a1eea5c1890cb3240d1d34f8895b6edd98f097a"
        },
        "inverse": {
          "git_blob": "167d143b956c0a555ccaba41b47ee671a36e4a30",
          "bytes": 848743,
          "sha256": "be7ddb1e0b980f96b09bf375b5e665b709342b450302cb92b29996c4feb9486c"
        }
      },
      "static": {
        "checker": {
          "git_blob": "b1c9ac747605518904350961a9edd7386d9217a0",
          "bytes": 20390,
          "sha256": "805934e79dac253e373351e0553f029b7c9f2657b0e0db51e1d7bbd1da9e0fc3"
        },
        "input_map": {
          "git_blob": "917e4297540a32c8feecb5b7a910df04ddac4421",
          "bytes": 24728,
          "sha256": "e1033bc9e01d0f92c0ee6e9e1c7af8a2b5d76ad84c1e9e974f73223848c7fb12"
        },
        "checks": {
          "git_blob": "8100553ce900d0f748194315077f30a90b925089",
          "bytes": 292631,
          "sha256": "6728c68ead84128c3f73841f5e01d6c9d3c010d78cf416c53226482c72391581"
        },
        "comparisons": 3109,
        "findings": [],
        "whole_input_roles": 116,
        "whole_input_unique_documents": 106,
        "whole_input_bytes": 13715323,
        "root_reproduced_exact": true
      },
      "actual_data_gate": {
        "git_blob": "226a2dfaac09b91b74a105ffca7396a50a6acd53",
        "bytes": 2916,
        "sha256": "561083ad263134d2ad38b7a156daf1a456f4cdcd891bc79dd9b494642a5d56b9"
      },
      "authority_component": {
        "git_blob": "f8f05b2270663e810a1d77c8f2a285bde119b437",
        "bytes": 2231,
        "sha256": "42d44d15d1d4c6797607a8dd1efd82bb4ea8b21fa0b4151177cfa047d9f88dd2"
      },
      "provisional_exact_body_review": {
        "git_blob": "e870d1155a3602a556ffec24693f8a9bd0f89d38",
        "bytes": 12447,
        "sha256": "e2a22036a79b98d55e5bbf8886370524ae8d1a655fd991b75d794fd4d5ccb64a"
      },
      "generated_SDK_qualification": {
        "git_blob": "5f5ad5f0285756bc700099a30585aae69e2cabe2",
        "bytes": 7224,
        "sha256": "5c3f0d22d0bb83e52ab9c587e7954f6ea4e96c158488414c9e9eb299f440e981"
      },
      "findings": [],
      "qualification": "The source/type guard, fresh-object installation, runtime, 19-region inverse and prior-authority validations were reviewed without changing the seven source/driver/API tuples. Actual data-only predicates all passed. This authorizes one frozen native Lean batch; it does not certify the fresh Lean sources before execution.",
      "original196": "OPEN",
      "unrestricted_all_N_DFA": "OPEN"
    },
    "complete_validation_receipt": {
      "schema": "P196_ROOT_NATIVE40_ACTUAL_DATA_GATE_RECEIPT_V1",
      "status": "ACTUAL_ORIGINAL_DATA_VALIDATION_PASS_CLOSED",
      "origin": {
        "run_id": 53282530661,
        "job_id": 165008301806,
        "head": "624b862dd0f236c1d410c7a544506b2701549eae",
        "attempt": 1,
        "run_number": 1
      },
      "entry": {
        "git_blob": "d0b916266328c6fd2eab41d33aae60b4d2262213",
        "bytes": 3330,
        "sha256": "e375a52acf94a3b3286d624281890ebd1077a74a7835d23a8c1e15d6bb7f241d"
      },
      "original_log_entry": {
        "git_blob": "643f3a865a1bcb584be0c82af01d7b4ce9ffb1a4",
        "bytes": 306,
        "sha256": "8f33c2a62f2616f3ce3a81ec200ecb8d750ce7d6f538568d98882d6ecc0c15c7"
      },
      "original_log": {
        "git_blob": "debe9cf2418e8d255fc98497a7d9531e014b5200",
        "bytes": 13533,
        "sha256": "4c388bcf77e370f70003f7d535cb56243ad08e1c698855ef6026fa96505218d5"
      },
      "run": {
        "git_blob": "ce1c9d3aa2aed1ccc0968a140f8749c4cdfa2a1f",
        "bytes": 12540,
        "sha256": "08077377ab6c0ae2af5ca4ba4f7606f0ed996548b29a1f3338ab84b65c3dd66e"
      },
      "jobs": {
        "git_blob": "aa5a2f43b4da23508d9d78ee7747b5257d0a3d9a",
        "bytes": 925,
        "sha256": "cb9a326b91f07d3ea9267f8f02d419d011ead7f6e696aa654281221d8430113a"
      },
      "envelope": {
        "git_blob": "f0b533582ff07d079497c33fbdffa7e0aa01b84f",
        "bytes": 1585,
        "sha256": "6343969030805fce5a25ce40f7ed67821af6be225ab39b612c48d7af98ecee86"
      },
      "result": {
        "git_blob": "199c1f65597a28b1a4834fe9bf07ecf37bbb9747",
        "bytes": 553505,
        "sha256": "01c989817d926a67f63f9f57115f14ee7df14f1d44d8220eb5e6e7b39fd16514"
      },
      "stdout": {
        "git_blob": "d5500eff46457925836932a7aad9a08f2fc3bbc6",
        "bytes": 236,
        "sha256": "a9c9c9aa945650601b95b042af03626f37d6d9efb75f16ac174a38c4ab8adecd"
      },
      "stderr": {
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "postcheck": {
        "git_blob": "9753b972e9058e709b522503ffecf330789dede8",
        "bytes": 2266,
        "sha256": "b3dfc41dfb151dfffa528a950497bac31655ff2ecef9a7164abf583811c772bd"
      },
      "actual_predicate_sites": 788,
      "actual_require_evaluations": 3641,
      "all_sites_visited": true,
      "whole_documents": 372,
      "whole_document_bytes": 46761034,
      "controller": {
        "git_blob": "8e5bc2d544e93a8efd6cd7454e5654e4315e53e9",
        "bytes": 948759,
        "sha256": "029d62c6946932aa3abddab5d711f23712d422008991a273486735a411c28454"
      },
      "manifest": {
        "git_blob": "e92973210755d667e57138ba68d8311cb716a332",
        "bytes": 225707,
        "sha256": "8b4e02c06d58e12c7372a9ddb82a7fd2cedd48d89d3076dceec97436b28d9d7f"
      },
      "scope": {
        "whole_controller_AST_parse": true,
        "selected_exact_functions_compiled_and_executed": true,
        "whole_controller_compile": false,
        "controller_main": false,
        "Lean_source_or_driver": false,
        "provider_restore": false
      },
      "automatic_retry_allowed": false
    },
    "original_log_entry": {
      "schema": "P196_ROOT_NATIVE40_ORIGINAL_LOG_ENTRY_V1",
      "run_id": 53283222991,
      "job_id": 165010515861,
      "head": "52cc9c558708c3f68c5a1841b88f9a7999f4ace4",
      "attempt": 1,
      "run_number": 1,
      "endpoint": "fetch_workflow_job_logs",
      "requests_authorized": 1,
      "automatic_retry": false
    }
  },
  "current_custody_record": {
    "schema": "P196_ROOT_NATIVE40_ORIGINAL_CUSTODY_V1",
    "status": "COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING",
    "origin": {
      "run_id": 53283222991,
      "job_id": 165010515861,
      "head": "52cc9c558708c3f68c5a1841b88f9a7999f4ace4",
      "stage": "7682838b89f2602b32a89bb4a7a9ab6bec078575",
      "attempt": 1,
      "run_number": 1
    },
    "run": {
      "git_blob": "22e036bc244b8095c7671b4ed4f979bfc597ee92",
      "bytes": 12558,
      "sha256": "9ebd37a3c3ae19925aa56edd677f11c8877ebe867e0e63c580d1bfa2dd17aeba"
    },
    "jobs": {
      "git_blob": "2424d625cee7b5c283b82df6322076739cf939f3",
      "bytes": 1081,
      "sha256": "21aaf848eac792a790b8deee33ce8e07efb11a050daa0746e26c94d47c189f57"
    },
    "result": {
      "git_blob": "8d9a8ddd38d4f83fc51237afa53c715f2167b851",
      "bytes": 1109,
      "sha256": "643a5870c19b8c0a08f763d213cc1e95385ca814df52c65b6ba6a6c78b6dedf8"
    },
    "inventory": {
      "git_blob": "bab80ac9a462b1695c2b43ecae9cef456387e77a",
      "bytes": 18702,
      "sha256": "0c4b54e6dfe9484e6d07c03e76187a05f9c32fe5878830457d8d5433463afb15"
    },
    "activation_published": {
      "git_blob": "ebe63f7139c51938f739dbfb43f90e2052c84771",
      "bytes": 1247,
      "sha256": "0a370051c45d2c73eaed1b30794d33e0b0add2a4a1014b8c337904f457df78ab"
    },
    "activation_saved": {
      "git_blob": "4c4f2b98ed93c128697b4df6c2b7e7764835461b",
      "bytes": 1247,
      "sha256": "2d19596c15df4c9f02795df7e12761b1c2c0eab200aac01af990664fb19714d9"
    },
    "activation_values_equal": true,
    "original_log": {
      "git_blob": "89c13f68b9bd8066f24d6c51dd3361a89830446f",
      "bytes": 26961,
      "sha256": "71fccef8be1a512cc8af7e5b9405f4840b2b2b0ad9295adf8ef9bca4d8e387eb"
    },
    "original_log_requests": 1,
    "log_entry": {
      "git_blob": "a10d80c42eeabe87aca8190dba54c883e286b263",
      "bytes": 296,
      "sha256": "2eb79869fe76659b2732fe62254cf6a7f2a15a1c8d5fe7ae8b4e847aa176c0c6"
    },
    "member_readback": {
      "git_blob": "b75c8d32a28b2269d11cc9cddea1d73b37a6087a",
      "bytes": 24215,
      "sha256": "46d33fee2146292cec45fb53dce497e7ba571defde06fb5b0b7edcc410e4804f"
    },
    "current_members": 72,
    "current_bytes": 2035461,
    "raw_tree": "60ad651a07fc4bc9d181cd715e535cae22cac5cd",
    "physical_checkpoint": "21a3275d58d249dbb09ac7310fb3fc93d1842d6f",
    "physical_readback": {
      "git_blob": "541995967d0f5163fc7ca7d40ca372b93b12dee4",
      "bytes": 16982,
      "sha256": "77fa9dfa420e9a8cfd2f0f2938acb418cadf0e861da9a59c3dca5f1131957a3d"
    },
    "prior_provider_compiler_invocations": 0,
    "all_member_bytes_available": true,
    "source_invocations": 6,
    "imported_type_invocations": 3,
    "full_public_types_pass": 6,
    "original_source_type_pass": [
      "P196.OriginalMotifScalarCoreProjection",
      "P196.OriginalMotifScalarProductiveEscape",
      "P196.OriginalMotifScalarSuffixCycleCountermodel"
    ],
    "original_source_fail": [
      "P196.OriginalMotifScalarCoreMiddlePacket",
      "P196.OriginalMotifScalarLeftStockPositive",
      "P196.OriginalMotifScalarPrefixStrip"
    ],
    "original_explicit_uninvoked": [
      "P196.OriginalMotifScalarPrefixMinimal"
    ],
    "findings": [],
    "observer_invocations": 0,
    "adopter_invocations": 0,
    "authority_status": "ACTUAL208_CURRENT1152_UNCHANGED_PENDING_ROOT_OBSERVER_AND_ADOPTION"
  },
  "document_pins": {
    "prior_providers": {
      "git_blob": "5c02bc85ea89d156b13a87a9adda8f4354e00a81",
      "bytes": 1022569,
      "sha256": "3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44"
    },
    "prior_consumption": {
      "git_blob": "7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e",
      "bytes": 59061,
      "sha256": "ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103"
    },
    "prior_adoption": {
      "git_blob": "8843d99bc6258ca00f6188f90d9ddbd5f164b9b7",
      "bytes": 168480,
      "sha256": "9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc"
    },
    "prior_ratification": {
      "git_blob": "145036d268356df02364348933ddbc81fd285c4a",
      "bytes": 3110,
      "sha256": "05ff7619a70ef80882446906be8b7533527677b7c34837a8ccaaa42f0e4a6860"
    },
    "prior_adopter_result": {
      "git_blob": "096278af827dc2cface6971f1a218404ddf6199b",
      "bytes": 2788723,
      "sha256": "9a0f494458d30ae663a291dca99cf863ee4b6343c9daba4735f52f66e74a55f7"
    },
    "prior_adopter_entry": {
      "git_blob": "b597c7a31f0448337f86b14f45d2128fecf86619",
      "bytes": 1939,
      "sha256": "23f2d95a23a4ad921ff6200a0296f35aabbbb5b4ca5cdef8ced9c5bdafebcdad"
    },
    "prior_adopter_receipt": {
      "git_blob": "048989df316e58a1756ade2fd81563e79a0920db",
      "bytes": 2568,
      "sha256": "06eced9c4d37696b710ca718a5bca2bcc3a7ad66af847287ee38b3b3805f3c76"
    },
    "prior_adopter_peer": {
      "git_blob": "6d912de0c3bcd7106ea42988da5572f13c6bb104",
      "bytes": 3665,
      "sha256": "07e8f4b2fc873acf31acd5626c9ac3d0fd17af7160140742c8a7af599f424c41"
    },
    "prior_adopter_postcheck": {
      "git_blob": "08e643da1e9bc377827f431467da48ddf7ca5812",
      "bytes": 2014,
      "sha256": "624e8871d506b369b8bd96aff94bdf6b74cb6ac4f63970c9c8d2f474bfcb3442"
    },
    "historical_native39_input_map": {
      "git_blob": "99682579cf3fb5a3741993d14e8fce1b9363ecc3",
      "bytes": 24315,
      "sha256": "891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f"
    },
    "plan": {
      "git_blob": "e73c467799ea086768771855473568dfa173ccbd",
      "bytes": 1022993,
      "sha256": "da37e5bc3747f6783c924dd1f3e7e5b10b2ea77e7bf11c56d5be273343e7fee9"
    },
    "observation": {
      "git_blob": "ebd40e9b9b7684f8f64ef842c79088ce66d51990",
      "bytes": 98346,
      "sha256": "ac1ba58a305f82d026836e3890154a943f55add605fb0032eba5505205da4984"
    },
    "observer_input": {
      "git_blob": "2da64b38d70ab87641c1399fa9561288afd453c8",
      "bytes": 42644,
      "sha256": "7e9b3e9559a3091b880440f56732dca46167a043be32b932ff483a654562de0b"
    },
    "observer_peer": {
      "git_blob": "e597c0db404887c480d8470190287eed0a1cc098",
      "bytes": 2798,
      "sha256": "4bfeed8576d2a51c56bd1399963f325631ce8ee7064d0aa47f390f0c1e25d208"
    },
    "observer_entry": {
      "git_blob": "dc27c7ee325387b3f98abf3f99c0002aaf946d0a",
      "bytes": 1315,
      "sha256": "f49c1f61f341684a716b43f582a40063847f3ecb21847eb4b7aebe56f8aa9a97"
    },
    "observer_receipt": {
      "git_blob": "e711fc646d53eb1a65c9f3cbf4c2b6865524499d",
      "bytes": 1613,
      "sha256": "85f5dfb381627aa47f2fe2f9ac6fd0249d10fb3c923ce4074880bb1b40a267d1"
    },
    "member_readback": {
      "git_blob": "b75c8d32a28b2269d11cc9cddea1d73b37a6087a",
      "bytes": 24215,
      "sha256": "46d33fee2146292cec45fb53dce497e7ba571defde06fb5b0b7edcc410e4804f"
    },
    "physical_stage_readback": {
      "git_blob": "541995967d0f5163fc7ca7d40ca372b93b12dee4",
      "bytes": 16982,
      "sha256": "77fa9dfa420e9a8cfd2f0f2938acb418cadf0e861da9a59c3dca5f1131957a3d"
    },
    "raw_tree_metadata": {
      "git_blob": "fd7dedaf0e51a101b9092237ec44f31989400a95",
      "bytes": 19766,
      "sha256": "2f1b6b5870999af02bcfa9522bce08ecb862b72479ee98c2c0283d3bf1e6883b"
    },
    "original_log_entry": {
      "git_blob": "a10d80c42eeabe87aca8190dba54c883e286b263",
      "bytes": 296,
      "sha256": "2eb79869fe76659b2732fe62254cf6a7f2a15a1c8d5fe7ae8b4e847aa176c0c6"
    },
    "current_publisher_source": {
      "git_blob": "d837517a5de8e74f4b9c4822b3e8df7836cb1490",
      "bytes": 5163,
      "sha256": "0b16d9877c9d38dd91b1b1722a1eea5c1890cb3240d1d34f8895b6edd98f097a"
    },
    "current_publication_entry": {
      "git_blob": "730c787dcab523a89cbe7e179f0d5654dd832cfc",
      "bytes": 1828,
      "sha256": "b394b44fa81bcfd81c45d41c839c190b35bfd3c1e8818fc582e71296747f69d2"
    },
    "current_publication_receipt": {
      "git_blob": "a8a0e44957f24b5342505a287fcdf67587955d65",
      "bytes": 2361,
      "sha256": "9729aa13bb63e530c048906947d28e13a935e6f64551b5ad884346d4703d3a6c"
    },
    "current_publication_result": {
      "git_blob": "27eb3e8268b79134429174fa4157ba85f7af5172",
      "bytes": 349,
      "sha256": "41b236f7b58aa14b67a77a7253d6f4ae5f990767285baca2c46a1b2698486a19"
    },
    "current_initial_stage_readback": {
      "git_blob": "0125a3b7a109731c8a0bb3454e4c727e97bd2c6c",
      "bytes": 20885,
      "sha256": "6322a94615ff85df41ca1dce56abeda0f792f61bbb54caf74e49c2c9cc1e243f"
    },
    "current_release": {
      "git_blob": "728ae92a25700e6e341ac34783afac4f70a8038f",
      "bytes": 2832,
      "sha256": "938acef75a75779ec85425b8aaecec9a9b3be9e7e610e327e749f58206277a2c"
    },
    "current_control_peer": {
      "git_blob": "648479d109101f588bbf6dd26e5dcab04ed423e7",
      "bytes": 3117,
      "sha256": "662dbda2f14323661ad3838a81448c2e0a3219e9f6230b5d8e424ba365ea22c7"
    },
    "current_manifest": {
      "git_blob": "e92973210755d667e57138ba68d8311cb716a332",
      "bytes": 225707,
      "sha256": "8b4e02c06d58e12c7372a9ddb82a7fd2cedd48d89d3076dceec97436b28d9d7f"
    },
    "complete_validation_receipt": {
      "git_blob": "226a2dfaac09b91b74a105ffca7396a50a6acd53",
      "bytes": 2916,
      "sha256": "561083ad263134d2ad38b7a156daf1a456f4cdcd891bc79dd9b494642a5d56b9"
    },
    "complete_validation_result": {
      "git_blob": "199c1f65597a28b1a4834fe9bf07ecf37bbb9747",
      "bytes": 553505,
      "sha256": "01c989817d926a67f63f9f57115f14ee7df14f1d44d8220eb5e6e7b39fd16514"
    },
    "companion_stage_readback": {
      "git_blob": "f0e4fa71e98464b8a8524a5e183f418ce3ae155d",
      "bytes": 27386,
      "sha256": "bc2477cf7ce193bd4fd4949326681a1a37350f5b2898c1c901a3cf4c0dfbf75b"
    }
  },
  "execution_by_author": {
    "adopter": 0,
    "observer": 0,
    "native": 0,
    "provider": 0,
    "source": 0,
    "driver": 0,
    "original_endpoints": 0,
    "refs": 0
  }
};
function validateFinite196Native40Adoption(input){
  const B=NATIVE40_ADOPTION_BINDINGS;
  const audit=[];
  const require=(ok,label)=>{audit.push({name:label,pass:!!ok});if(!ok)throw Error("Native40 adoption input: "+label);};
  const exact=(a,b,label)=>require(equal(a,b),label);
  const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
  const copy=v=>JSON.parse(JSON.stringify(v));
  const read=(w,label,pin)=>{
    require(w&&typeof w.raw==="string"&&pinOK(w.pin),label+" complete wrapper");
    exact(textPin(w.raw),w.pin,label+" complete byte identity");
    if(pin)exact(w.pin,pin,label+" exact immutable authority");
    return JSON.parse(w.raw);
  };
  exact(input.schema,"P196_FINITE196_NATIVE40_ADOPTION_BUILDER_INPUT_V1","exact current input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete current document map");
  exact(Object.keys(D).sort(),Object.keys(B.document_pins).sort(),"all exact current input roles");
  const values={};
  for(const [key,pin] of Object.entries(B.document_pins)){
    if(key==="current_publisher_source"){
      require(D[key]&&typeof D[key].raw==="string"&&pinOK(D[key].pin),"complete publisher source");
      exact(textPin(D[key].raw),pin,"whole publisher identity");exact(D[key].pin,pin,"publisher wrapper identity");
    }else values[key]=read(D[key],key,pin);
  }
  for(const [key,record] of Object.entries(B.records))exact(values[key],record,"entire exact current metadata record "+key);
  const retainedMap=values.historical_native39_input_map;
  exact([retainedMap.schema,retainedMap.input_schema,retainedMap.source,retainedMap.bindings],
    ["P196_NATIVE39_ADOPTER_INPUT_MAP_V1","P196_FINITE196_NATIVE39_ADOPTION_BUILDER_INPUT_V1",B.historical_native39_source,B.historical_native39_bindings],
    "retained Native39 exact validation interface");
  const retainedInput=input.retained_native39;
  require(retainedInput&&typeof retainedInput==="object","complete retained Native39 immutable-map hydration");
  exact(retainedInput.schema,retainedMap.input_schema,"retained Native39 input schema");
  exact(Object.keys(retainedInput.documents).sort(),Object.keys(retainedMap.documents).sort(),"all exact retained Native39 document roles");
  for(const[key,pin]of Object.entries(retainedMap.documents))exact(retainedInput.documents[key].pin,pin,"retained Native39 exact role "+key);
  exact(retainedInput.retained_native38.schema,retainedMap.retained_native38.schema,"retained Native38 input schema");
  for(const group of ["documents","retained_native37_documents"]){
    exact(Object.keys(retainedInput.retained_native38[group]).sort(),Object.keys(retainedMap.retained_native38[group]).sort(),"all exact retained historical group "+group);
    for(const[key,pin]of Object.entries(retainedMap.retained_native38[group]))exact(retainedInput.retained_native38[group][key].pin,pin,"retained complete historical identity "+group+"."+key);
  }
  const retained=validateFinite196Native39Adoption(retainedInput);
  exact(retained.status,"EXACT_ACTUAL_OBSERVATION_AND_LITERAL205_UNION_VALIDATED","all literal Native39 and older source/type/partial validation gates");
  const plan=values.plan,prior=values.prior_providers,ledger=values.prior_consumption,priorAdoption=values.prior_adoption,ratification39=values.prior_ratification;
  const union=prior;
  const priorEntry=values.prior_adopter_entry,priorReceipt=values.prior_adopter_receipt,priorResult=values.prior_adopter_result,priorPeer=values.prior_adopter_peer,priorPostcheck=values.prior_adopter_postcheck;
  const obs=values.observation,observedInput=values.observer_input,rawReadback=values.member_readback,physicalReadback=values.physical_stage_readback,companionReadback=values.companion_stage_readback;
  exact([prior.schema,prior.status],["P196_ACTUAL208_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE39_PARTITION_ADOPTED"],"actual208 authority schema");
  exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[208,208,119365528],"exact current208 counts and whole bytes");
  exact(prior.providers,retained.prospectiveProviders,"all208 provider rows satisfy complete retained validation");
  exact(prior.providers.slice(0,205),retained.union.providers,"entire first205 retained qualification rows literal");
  exact(prior.providers.slice(0,203),retained.prior.providers,"original203 Native39 execution scope literal");
  exact([prior.adoption,prior.current1152],[D.prior_adoption.pin,D.prior_consumption.pin],"actual208 adoption/current identities");
  exact([priorAdoption.schema,priorAdoption.status],["P196_FINITE196_NATIVE39_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE39_PARTITION"],"exact prior complete Native39 adoption");
  exact(priorAdoption.source_and_type_admissions,retained.admissions,"only three exact actual39 source/type admissions");
  exact([priorAdoption.consumed,priorAdoption.rejected_sources,priorAdoption.uninvoked,priorAdoption.unresolved_sources,priorAdoption.no_source_entry,priorAdoption.held_source_objects],
    [retained.consumed,retained.rejected,retained.uninvoked,retained.unresolved,retained.notEntered,retained.heldSourceObjects],"whole prior Native39 mixed partition retained");
  exact(ledger.excluded_source_ids,retained.ids,"all prior1152 exact consumed identities");
  exact([ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1152,1152,1152],"unique complete current1152");
  exact(prior.binary_full_readback,{prior205:retained.union.binary_full_readback,native39:retainedInput.documents.member_readback.pin},"literal outer prior205/native39 existing binary custody");
  exact(ratification39.actual_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin},"actual208 ratified whole output identities");
  exact([ratification39.schema,ratification39.status,ratification39.providers,ratification39.current_source_exclusions,ratification39.total_object_bytes],
    ["P196_ROOT_ACTUAL208_AUTHORITY_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL39_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL205",208,1152,119365528],"exact fresh actual208 Root ratification layout");
  exact([ratification39.actual_adopter_entry,ratification39.actual_adopter_result,ratification39.actual_adopter_receipt,ratification39.postcheck],
    [D.prior_adopter_entry.pin,D.prior_adopter_result.pin,D.prior_adopter_receipt.pin,D.prior_adopter_postcheck.pin],"exact actual39 data-adopter evidence chain");
  exact([ratification39.new_admissions,ratification39.new_consumptions,ratification39.first205_complete_rows_literal,ratification39.failed_sources_not_admitted,ratification39.all_original_execution_provenance_retained,ratification39.no_original_endpoint_or_compiler_replay],
    [3,6,true,true,true,true],"actual39 exact complete qualification and no replay");
  exact([ratification39.original196,ratification39.unrestricted_original_all_N_DFA],["OPEN","OPEN"],"no global mathematical promotion");
  exact([priorEntry.source,priorEntry.bindings,priorEntry.input_map,priorEntry.root_peer],
    [B.historical_native39_source,B.historical_native39_bindings,D.historical_native39_input_map.pin,D.prior_adopter_peer.pin],"prior actual entry exact reviewed helper and hydration map");
  exact([priorEntry.invocation_number,priorEntry.automatic_retry_allowed,priorEntry.source_or_type_compilation,priorEntry.original_endpoint_requests],[1,false,0,0],"one actual prior pure-data call and no compilation");
  exact([priorReceipt.schema,priorReceipt.status],["P196_ROOT_NATIVE39_DATA_ADOPTER_RECEIPT_V1","ACTUAL_DATA_ADOPTER_COMPLETED_ONCE_DOCUMENTS_VERIFIED"],"prior actual receipt complete status");
  exact([priorReceipt.source,priorReceipt.input_map,priorReceipt.entry,priorReceipt.result,priorReceipt.root_peer,priorReceipt.postcheck],
    [B.historical_native39_source,D.historical_native39_input_map.pin,D.prior_adopter_entry.pin,D.prior_adopter_result.pin,D.prior_adopter_peer.pin,D.prior_adopter_postcheck.pin],"prior actual receipt complete immutable chain");
  exact(priorReceipt.documents,{adoption:D.prior_adoption.pin,current:D.prior_consumption.pin,providers:D.prior_providers.pin},"prior actual receipt exact output roles");
  exact([priorReceipt.actual_data_adopter_invocations,priorReceipt.observer_native_source_type_original_endpoint_replays,priorReceipt.automatic_retry_allowed],[1,0,false],"prior actual data invocation accounting");
  exact([priorResult.schema,priorResult.status,priorResult.complete_batch],["P196_FINITE196_NATIVE39_ADOPTION_BUILDER_RESULT_V1","DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",true],"prior completed data result");
  exact(priorResult.execution,{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},"prior data builder performs no runtime or publication actions");
  exact(priorResult.counts,priorReceipt.counts,"prior result and receipt exact whole dimensions");
  for(const[name,role,value]of [["providers","prior_providers",prior],["current","prior_consumption",ledger],["adoption","prior_adoption",priorAdoption]]){
    exact(read(priorResult.documents[name],"prior actual result complete "+name,D[role].pin),value,"prior actual output whole record "+name);
    exact(priorResult.documents[name].raw,D[role].raw,"prior actual output full serialization "+name);
  }
  exact(priorPeer.subject,{source:B.historical_native39_source,bindings:B.historical_native39_bindings,input_map:D.historical_native39_input_map.pin},"prior full distinct reviewed subject");
  exact(priorPeer.findings,[],"prior distinct review no findings");
  exact([priorPostcheck.entry,priorPostcheck.result,priorPostcheck.comparisons,priorPostcheck.findings,priorPostcheck.actual_builder_invocations],
    [D.prior_adopter_entry.pin,D.prior_adopter_result.pin,21,[],1],"actual prior postcheck exact source/result/entry accounting");
  require(priorPostcheck.checks.length===21&&priorPostcheck.checks.every(r=>r.ok===true),"all21 independent prior postchecks passed");
  exact([plan.baseline.actual208,plan.baseline.current1152,plan.baseline.native39_adoption,plan.baseline.native39_ratification],
    [D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin,D.prior_ratification.pin],"frozen40 control exact208/current1152 authority");
  exact(plan.prior_actual_authority.native39_actual_authority,{...ratification39.actual_authority,ratification:D.prior_ratification.pin},"observer plan exact prior actual authority");
  exact(plan.prior_actual_authority.native39_ratification,ratification39,"whole fresh compact prior ratification");
  exact(plan.prior_actual_authority.native39_original_execution_authority,priorAdoption.original_execution_authority,"original203 execution retained separately");
  exact(plan.prior_actual_authority.native39_concurrent_held_union,priorAdoption.concurrent_held_qualification_union,"historical held205 union retained separately");
  exact(plan.prior_actual_authority.source_and_type_admissions,priorAdoption.source_and_type_admissions,"whole prior admitted source/type rows");
  exact(plan.expected_restore.providers.length,208,"original40 restores all208 admitted objects");
  exact(plan.counts,B.expected_counts,"frozen seven-source counts");
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy208 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"actual40 original208 execution origin");
  exact(plan.concurrent_held_union_policy.original_provider_table,D.prior_providers.pin,"observer original208 authority is immutable");
  exact([plan.concurrent_held_union_policy.observer_rebase_allowed,plan.concurrent_held_union_policy.later_data_union_requires_exact_ratified_authority],[false,true],"explicit concurrent held-union boundary");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact actual observer input");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){native[name]=read(observedInput.documents[name],"actual original "+name);refs[name]=observedInput.documents[name].pin;}
  exact(Object.keys(observedInput.documents).sort(),["activation","custody","inventory","jobs","result","run"],"all six original document roles");
  exact(obs.schema,"P196_FINITE196_NATIVE40_OBSERVATION_V1","current observation schema");
  require(["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","VERIFIED_INCOMPLETE_NATIVE_OUTPUT","VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"].includes(obs.status),"verified actual observation status");
  exact(obs.findings,[],"no actual observation findings");
  require(Array.isArray(obs.checks)&&obs.checks.length>0&&obs.checks.every(r=>r.pass===true)&&obs.comparisons===obs.checks.length,"all actual observer predicates pass");
  exact(obs.plan,B.plan,"actual observer exact plan");
  exact(obs.documents,refs,"all six original observer document pins");
  exact([obs.run_id,obs.job_id,obs.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"observation exact actual origin");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"actual observer no replay");
  exact([native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"],"sole terminal original run");
  require(Array.isArray(native.jobs.jobs)&&native.jobs.jobs.length===1,"one original native job");
  exact([native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"],"sole terminal original job identity");
  exact(native.activation,plan.original_activation,"entire original published activation");
  exact(refs.activation,plan.frozen.activation,"original activation byte identity");
  const inv=native.inventory,custody=native.custody;
  exact([native.result.schema,native.result.run_id,native.result.head],["P196_FINITE196_NATIVE40_RESULT_V1",B.origin.run_id,B.origin.head],"actual original result origin");
  exact(native.result.inventory,refs.inventory,"original result inventory identity");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE40_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"exact whole current inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"complete original member inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"actual observer read every original member");
  exact(refs.custody,B.actual_evidence.custody,"exact raw Root custody identity");
  exact(custody,B.current_custody_record,"whole actual Root custody record retained");
  exact([custody.schema,custody.status],["P196_ROOT_NATIVE40_ORIGINAL_CUSTODY_V1","COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING"],"actual immutable pre-observation custody schema");
  exact(custody.origin,B.origin,"current custody full original origin");
  for(const key of ["run","jobs","result","inventory"])exact(custody[key],refs[key],"direct current custody pin "+key);
  exact([custody.activation_published,custody.activation_values_equal],[refs.activation,true],"distinct activation serialization preserves whole values");
  exact(custody.activation_saved,inv.files.find(r=>r.path==="ACTIVATE.json").pin,"actual saved activation member identity");
  require(!equal(custody.activation_saved,refs.activation),"distinct published and native serialization pins retained");
  exact([custody.member_readback,custody.physical_readback,custody.physical_checkpoint],[D.member_readback.pin,D.physical_stage_readback.pin,B.actual_evidence.physical_commit],"current custody physical whole-read chain");
  exact([custody.raw_tree,custody.current_members,custody.current_bytes,custody.all_member_bytes_available,custody.findings],[inv.raw_tree,inv.file_count,inv.total_bytes,true,[]],"complete current custody counts and whole bytes");
  exact([custody.source_invocations,custody.imported_type_invocations,custody.prior_provider_compiler_invocations],[6,3,0],"exact original source/type entries and no accepted-source recompile");
  exact([custody.original_source_type_pass,custody.original_source_fail,custody.original_explicit_uninvoked],[[0,5,6].map(i=>plan.targets[i].module),[1,2,3].map(i=>plan.targets[i].module),[plan.targets[4].module]],"Root preserved measured source/type partition");
  exact(custody.full_public_types_pass,6,"six complete current public types");
  exact([custody.observer_invocations,custody.adopter_invocations],[0,0],"immutable custody pre-observation snapshot stays truthful");
  exact([rawReadback.schema,rawReadback.status],["P196_ROOT_NATIVE40_ORIGINAL_COMPLETE_MEMBER_READBACK_V1","ALL_ORIGINAL_MEMBER_BYTES_VERIFIED"],"actual complete member readback schema");
  exact([rawReadback.inventory,rawReadback.raw_tree],[refs.inventory,inv.raw_tree],"whole member readback exact original identities");
  exact([rawReadback.physical_checkpoint,rawReadback.physical_readback],[B.actual_evidence.physical_commit,D.physical_stage_readback.pin],"whole member physical checkpoint");
  exact([rawReadback.file_count,rawReadback.unique_blob_count,rawReadback.total_bytes,rawReadback.text_paths,rawReadback.binary_paths,rawReadback.findings],[inv.file_count,inv.unique_blob_count,inv.total_bytes,66,6,[]],"complete72/66text/6binary cardinality");
  exact([rawReadback.text_bytes,rawReadback.binary_bytes,rawReadback.original_log_requests,rawReadback.prior_provider_binary_acquisitions],[744533,1290928,1,0],"whole byte partition and no prior-provider binary acquisition");
  require(Array.isArray(rawReadback.files)&&rawReadback.files.length===inv.file_count,"every whole current member represented");
  require(rawReadback.files.every(r=>r.whole_bytes_available===true),"every original member fully available");
  const binaryRows=rawReadback.files.filter(r=>r.path.endsWith(".olean"));
  exact(binaryRows.length,6,"all six complete original binary objects");
  require(Array.isArray(rawReadback.binary_readbacks)&&rawReadback.binary_readbacks.length===binaryRows.length,"whole binary readback rows complete");
  exact(rawReadback.binary_readbacks.map(r=>r.path).sort(),binaryRows.map(r=>r.path).sort(),"exact binary whole-read membership");
  for(const row of rawReadback.binary_readbacks){
    exact([row.pin,row.encoding,row.whole_verified,row.physical_checkpoint],[binaryRows.find(r=>r.path===row.path).pin,"base64",true,B.actual_evidence.physical_commit],"binary original whole bytes "+row.path);
  }
  const rb={...rawReadback,members:rawReadback.files.map(r=>({path:r.path,pin:r.pin,matched:r.whole_bytes_available===true}))};
  const physicalPaths=new Map(),companionPaths=new Map();
  for(const [record,bound,paths,label] of [[physicalReadback,B.actual_physical_checkpoint,physicalPaths,"original"],[companionReadback,B.actual_companion_checkpoint,companionPaths,"companion"]]){
    exact([record.schema,record.status,record.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"complete "+label+" placement");
    exact([record.commit,record.tree,record.parent,record.paths],[bound.commit,bound.tree,bound.parent,bound.paths],"exact "+label+" checkpoint tuple");
    require(Array.isArray(record.checks)&&record.checks.length===record.paths,"all "+label+" placement rows");
    for(const row of record.checks){require(typeof row.path==="string"&&!paths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched "+label+" path");paths.set(row.path,row.sha);}
  }
  const rawPrefix=plan.checkpoint_root+"/original/",metadataPrefix=plan.checkpoint_root+"/";
  exact([rawPrefix,metadataPrefix],[B.actual_member_prefix,B.actual_metadata_prefix],"exact original path prefixes");
  for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"exact original physical member "+row.path);
  const rawTree=values.raw_tree_metadata;
  exact([rawTree.sha,rawTree.truncated],[inv.raw_tree,false],"whole original raw tree metadata");
  exact(rawTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0])),inv.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole original tree exactly equals inventory");
  const originalCompanions={
    [rawPrefix+"ORIGINAL_RUN.json"]:refs.run,[rawPrefix+"ORIGINAL_JOBS.json"]:refs.jobs,
    [rawPrefix+"RESULT.json"]:refs.result,[rawPrefix+"INVENTORY.json"]:refs.inventory,
    [rawPrefix+"RAW_TREE.json"]:D.raw_tree_metadata.pin,[rawPrefix+"ORIGINAL_LOG.txt"]:custody.original_log,
    [rawPrefix+"ORIGINAL_LOG_ENTRY.json"]:D.original_log_entry.pin,
    [metadataPrefix+"PUBLISHER_ENTRY.json"]:D.current_publication_entry.pin,
    [metadataPrefix+"PUBLISHER_RESULT.json"]:D.current_publication_result.pin,
    [metadataPrefix+"PUBLISHER_RECEIPT.json"]:D.current_publication_receipt.pin
  };
  exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).sort(),[...inv.files.map(r=>rawPrefix+r.path),...Object.keys(originalCompanions).filter(path=>path.startsWith(rawPrefix))].sort(),"exact physical72 original members plus seven identified original companions");
  for(const [path,pin] of Object.entries(originalCompanions)){require(pinOK(pin),"whole original companion pin "+path);exact(physicalPaths.get(path),pin.git_blob,"exact original physical companion "+path);}
  const companionRoles={custody:refs.custody,member_readback:D.member_readback.pin,observer_peer:B.observer_peer,observer_entry:D.observer_entry.pin,observation:D.observation.pin,observer_receipt:D.observer_receipt.pin,observer_source:B.observer,plan:B.plan,observer_interface:B.observer_interface,observer_input:D.observer_input.pin};
  exact(Object.keys(B.companion_role_paths).sort(),Object.keys(companionRoles).sort(),"all exact current observer companion roles");
  for(const[role,pin]of Object.entries(companionRoles)){
    const path=B.companion_role_paths[role];require(typeof path==="string"&&path.startsWith(metadataPrefix),"exact current companion prefix "+role);
    exact(companionPaths.get(path),pin.git_blob,"exact physical observer companion "+role);
  }
  const logEntry=values.original_log_entry;
  exact([logEntry.schema,logEntry.run_id,logEntry.job_id,logEntry.head,logEntry.attempt,logEntry.run_number,logEntry.requests_authorized,logEntry.automatic_retry],["P196_ROOT_NATIVE40_ORIGINAL_LOG_ENTRY_V1",B.origin.run_id,B.origin.job_id,B.origin.head,1,1,1,false],"exact sole original log entry");
  exact([custody.log_entry,custody.original_log,custody.original_log_requests],[D.original_log_entry.pin,B.actual_evidence.original_log,1],"original log whole pin and single-request custody");
  const observerReceipt=values.observer_receipt,observerEntry=values.observer_entry,observerPeer=values.observer_peer;
  exact([observerReceipt.schema,observerReceipt.status],["P196_ROOT_NATIVE40_ACTUAL_OBSERVER_RECEIPT_V1","ACTUAL_ORIGINAL_OBSERVER_COMPLETE_NO_ADMISSION_YET"],"current actual observer receipt");
  exact([observerReceipt.entry,observerReceipt.result,observerReceipt.source,observerReceipt.plan,observerReceipt.input,observerReceipt.peer],
    [D.observer_entry.pin,D.observation.pin,B.observer,B.plan,D.observer_input.pin,B.observer_peer],"current observer exact entry/source/input/result");
  exact([observerReceipt.comparisons,observerReceipt.findings,observerReceipt.complete_batch,observerReceipt.all_current_members_read,observerReceipt.current_member_count,observerReceipt.admitted_candidates,observerReceipt.public_types,observerReceipt.ordered_audits],
    [obs.comparisons,[],obs.complete_batch,true,inv.file_count,obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],"receipt reflects actual complete observation");
  exact([observerReceipt.actual_observer_invocations,observerReceipt.prior_provider_recompilations,observerReceipt.original_endpoint_requests,observerReceipt.adopter_invocations],[1,0,0,0],"one actual observer and no native/original/adopter replay");
  exact([observerEntry.schema,observerEntry.status],["P196_ROOT_NATIVE40_OBSERVER_ENTRY_V1","ROOT_AUTHORIZED_SINGLE_PURE_CURRENT_BYTE_OBSERVATION"],"exact sole actual observer entry");
  exact([observerEntry.source,observerEntry.plan,observerEntry.input,observerEntry.peer,observerEntry.origin],[B.observer,B.plan,D.observer_input.pin,B.observer_peer,{run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head}],"actual observer entry exact subject/origin");
  exact([observerEntry.current_member_count,observerEntry.current_member_bytes,observerEntry.authorized_observer_invocations,observerEntry.automatic_retry_allowed,observerEntry.source_or_type_or_provider_compiler_invocations_authorized],[inv.file_count,inv.total_bytes,1,false,0],"actual entry whole member counts and isolated boundary");
  exact([observerPeer.schema,observerPeer.status,observerPeer.findings],["P196_ROOT_NATIVE40_BOUND_OBSERVER_PEER_V1","CLOSED_BOUND_OBSERVER_CURRENT_EVIDENCE_REVIEW",[]],"distinct bound observer review closed");
  exact(observerPeer.subject,{source:B.observer,plan:B.plan,input:D.observer_input.pin},"current exact observer review subject");
  exact([observerPeer.static_checker,observerPeer.static_input_map,observerPeer.exact_reproduced_checks,observerPeer.static_comparisons],[B.observer_static_review.checker,B.observer_static_review.input_map,B.observer_static_review.checks,343],"complete reproduced current observer static");
  require(observerPeer.root_checks.length===5&&observerPeer.root_checks.every(r=>r.ok===true)&&observerPeer.comparison_count===348,"all five Root joins plus343 complete checks");
  exact([observerPeer.actual_custody,observerPeer.whole_member_readback,observerPeer.physical_checkpoint,observerPeer.member_count,observerPeer.member_bytes,observerPeer.pre_entry_all_members_rehydrated],[refs.custody,D.member_readback.pin,B.actual_evidence.physical_commit,inv.file_count,inv.total_bytes,true],"distinct review whole current-byte bindings");
  exact(observerPeer.execution,{observer:0,source_compiler:0,type_compiler:0,original_endpoint:0},"distinct review remains pure");

  exact(plan.current_publication_history,B.current_native40_publication_history,"whole actual40 publication history");
  exact(plan.complete_validation_preflight,B.actual_complete_validation_preflight,"whole separate complete Python data gate");
  exact(plan.syntax_only_preflight,B.actual_syntax_preflight,"historical syntax-only qualification retained");
  const publicationReceipt=values.current_publication_receipt,publicationEntry=values.current_publication_entry,publicationSuccess=values.current_publication_result;
  exact([publicationReceipt.schema,publicationReceipt.status],["P196_ROOT_NATIVE40_PUBLICATION_RECEIPT_V1","ORIGINAL_NATIVE40_ENTERED_RESULTS_PENDING"],"actual publisher immutable precompletion receipt schema");
  exact([publicationReceipt.entry,publicationReceipt.publisher,publicationReceipt.result,publicationReceipt.activation],[D.current_publication_entry.pin,B.control_publisher,D.current_publication_result.pin,refs.activation],"current publisher complete immutable chain");
  exact([publicationReceipt.stage_commit,publicationReceipt.stage_readback,publicationReceipt.origin,publicationReceipt.automatic_retry_allowed],[B.origin.stage,D.current_initial_stage_readback.pin,{run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head,attempt:1,run_number:1},false],"actual original registration and publication stage");
  exact([publicationReceipt.original_log_requests,publicationReceipt.observer_invocations,publicationReceipt.adopter_invocations],[0,0,0],"immutable publisher precompletion counters retained");
  exact([publicationEntry.schema,publicationEntry.status,publicationEntry.publisher,publicationEntry.controller,publicationEntry.manifest,publicationEntry.workflow,publicationEntry.peer,publicationEntry.release],["P196_ROOT_NATIVE40_NATIVE_PUBLICATION_ENTRY_V1","ROOT_AUTHORIZED_ONE_FIXED_BATCH_PUBLICATION",B.control_publisher,plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"exact current publisher entry");
  exact([publicationEntry.stage_commit,publicationEntry.stage_readback,publicationEntry.automatic_retry_allowed],[B.origin.stage,D.current_initial_stage_readback.pin,false],"publisher actual original parent");
  exact([publicationEntry.source_count,publicationEntry.complete_public_type_count,publicationEntry.ordered_audit_count,publicationEntry.prior_provider_compiler_invocations_authorized],[7,21,21,0],"exact single fixed seven-source authorization");
  exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.ref.success,publicationSuccess.checks],[B.origin.stage,B.origin.head,refs.activation,true,6],"original publication six parent checks");
  exact([native.activation.controller,native.activation.manifest,native.activation.workflow,native.activation.peer,native.activation.release],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"actual activation exact frozen source controls");
  exact([native.activation.source_count,native.activation.full_public_type_count,native.activation.ordered_audit_count,native.activation.prior_provider_compiler_invocations_authorized],[7,21,21,0],"frozen seven sources21 types and no provider recompile");
  exact([B.current_native40_publication_history.publisher_invocations,B.current_native40_publication_history.actual_native_activations],[1,1],"whole current publisher/native history");
  const publisherSource=D.current_publisher_source;
  for(const token of ['const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});','checks:checks.length','return{activation_absent:true};','throw Error("native40 actual-parent mismatch "+name)','force:false','release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"','Object.prototype.hasOwnProperty.call(release,k)'])require(publisherSource.raw.includes(token),"literal reviewed publisher guard "+token);
  const rootRelease=values.current_release,rootPeer=values.current_control_peer,currentManifest=values.current_manifest;
  exact([rootRelease.schema,rootRelease.status],["P196_ROOT_FINITE196_NATIVE40_RELEASE_V1","ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"],"exact current flat release");
  for(const [key,pin] of Object.entries({controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,peer:plan.frozen.control_peer,publisher:B.control_publisher}))exact(rootRelease[key],pin,"literal current flat release "+key);
  exact([rootRelease.source_count,rootRelease.public_type_count,rootRelease.ordered_audit_count,rootRelease.source_invocations_authorized,rootRelease.prior_provider_compiler_invocations_authorized,rootRelease.automatic_retry_allowed],[7,21,21,7,0,false],"release fixed scope and no replay");
  exact(rootRelease.source_order,plan.targets.map(t=>t.module),"released exact topological source order");
  exact(rootRelease.current_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin},"released exact adopted208 authority");
  exact([rootPeer.schema,rootPeer.status,rootPeer.findings],["P196_ROOT_FINITE196_NATIVE40_CONTROL_PEER_V1","CLOSED_COMPACT_FINITE196_NATIVE40_CONTROL",[]],"actual current control peer closed");
  exact([rootPeer.subject.controller,rootPeer.subject.manifest,rootPeer.subject.workflow,rootPeer.subject.publisher],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,B.control_publisher],"whole current control subject");
  exact([rootPeer.static.comparisons,rootPeer.static.findings,rootPeer.static.root_reproduced_exact,rootPeer.static.whole_input_roles,rootPeer.static.whole_input_unique_documents,rootPeer.static.whole_input_bytes],[3109,[],true,116,106,13715323],"complete reproduced current static review");
  exact([currentManifest.counts,currentManifest.limits],[plan.counts,plan.limits],"literal frozen counts and limits");
  exact(currentManifest.baseline,plan.baseline,"entire original208 manifest baseline");
  exact(currentManifest.current_consumption,{authority:D.prior_consumption.pin,count:1152,excluded_source_ids:ledger.excluded_source_ids},"unchanged full original1152 source ledger");
  exact(currentManifest.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),plan.expected_inputs_verified.verified,"all seven exact current source/driver/API/peer tuples");
  exact([plan.expected_inputs_verified.manifest,plan.expected_inputs_verified.baseline,plan.expected_inputs_verified.counts,plan.expected_inputs_verified.excluded_source_count],[plan.frozen.manifest,plan.baseline,plan.counts,1152],"exact full original verification output");
  const initialStageReadback=values.current_initial_stage_readback;
  exact([initialStageReadback.schema,initialStageReadback.status,initialStageReadback.commit,initialStageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.origin.stage,0],"actual current control-stage byte custody");
  require(initialStageReadback.checks.length===initialStageReadback.paths&&initialStageReadback.checks.every(r=>r.matched===true),"all current stage placements exact");
  const expectedControlRows=["controller","manifest","workflow","peer","release"].map(name=>({name,path:name==="workflow"?plan.workflow_path:plan.checkpoint_root+"/"+({controller:"CONTROLLER.py",manifest:"MANIFEST.json",peer:"PEER.json",release:"ROOT_RELEASE.json"}[name]),pin:plan.frozen[name==="peer"?"control_peer":name]}));
  for(const row of expectedControlRows)require(initialStageReadback.checks.some(x=>x.path===row.path&&x.sha===row.pin.git_blob&&x.matched===true),"canonical current staged control "+row.name);
  const gateReceipt=values.complete_validation_receipt,gateResult=values.complete_validation_result;
  exact([gateReceipt.schema,gateReceipt.status],["P196_ROOT_NATIVE40_ACTUAL_DATA_GATE_RECEIPT_V1","ACTUAL_ORIGINAL_DATA_VALIDATION_PASS_CLOSED"],"actual complete isolated data gate closed");
  exact([gateReceipt.controller,gateReceipt.manifest,gateReceipt.result],[plan.frozen.controller,plan.frozen.manifest,D.complete_validation_result.pin],"gate exact controller/manifest/result roles");
  exact([rootRelease.actual_data_gate,rootPeer.actual_data_gate,publicationEntry.actual_data_gate],[D.complete_validation_receipt.pin,D.complete_validation_receipt.pin,D.complete_validation_receipt.pin],"control/publisher bind separate actual full Python gate");
  exact([gateResult.schema,gateResult.status,gateResult.input,gateResult.documents_whole_read,gateResult.document_bytes,gateResult.findings],["P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_RESULT_V1","PASS_COMPLETE_PINNED_VALIDATION",B.actual_complete_validation_preflight.input,372,46761034,[]],"actual gate all372 whole documents");
  require(Array.isArray(gateResult.cases)&&gateResult.cases.length===1,"exact sole data validation case");
  const gateCase=gateResult.cases[0];
  exact([gateCase.name,gateCase.controller,gateCase.manifest,gateCase.actual_outcome,gateCase.matches_expected,gateCase.exception,gateCase.require_evaluations,gateCase.validate_inputs_distinct_require_sites,gateCase.validate_inputs_predicate_sites.length,gateCase.validate_inputs_unvisited_require_sites,gateCase.require_failures,gateCase.api_adapter_attempts],["fresh_native40_full_validation",plan.frozen.controller,plan.frozen.manifest,"RETURNED",true,null,3641,788,788,[],[],[]],"every complete actual Python predicate reached successfully");
  exact(gateCase.inputs_verified,plan.expected_inputs_verified,"full actual original verification output equals reviewed plan");
  exact([gateReceipt.actual_require_evaluations,gateReceipt.actual_predicate_sites,gateReceipt.all_sites_visited,gateReceipt.whole_documents,gateReceipt.whole_document_bytes],[3641,788,true,372,46761034],"actual complete gate counters");
  exact(gateReceipt.scope,{whole_controller_AST_parse:true,selected_exact_functions_compiled_and_executed:true,whole_controller_compile:false,controller_main:false,Lean_source_or_driver:false,provider_restore:false},"exact actual gate parse/selected-function scope without whole-module execution");
  exact([gateResult.execution.data_only_checker_invocations,gateResult.execution.extracted_validate_inputs_invocations],[1,1],"single isolated data gate execution");
  for(const key of ["whole_controller_module_execution","controller_main_invocations","runtime_installs","provider_restores","source_compiler_invocations","imported_type_compiler_invocations","original_endpoint_requests","observer_invocations","adopter_invocations","publisher_invocations"])exact(gateResult.execution[key],0,"complete data gate no "+key);
  exact([native.result.old_original_endpoint_requests,native.result.git_ref_changes],[0,0],"actual native result no old endpoint/ref action");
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
  if(consumed.length)exact(obs.restored_providers,208,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===208,"preentry restore scope");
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
  const totalProviders=208+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1152+consumed.length,"only actually consumed fresh identities added");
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
  const heldSourceStates=rejected.filter(s=>s.status==="SOURCE_PASS_TYPE_REJECTED"||s.status==="SOURCE_PASS_TYPE_TIMEOUT");
  const heldSourceObjects=heldSourceStates.map(s=>{
    const t=targets[s.index],folder="source_"+s.index,tf=folder+"_public_types";
    require(s.held_object&&pinOK(s.held_object)&&s.held_object.bytes>0,"positive held original source object "+s.index);
    exact(member(folder+"/"+t.module.split(".").at(-1)+".olean"),s.held_object,"whole held object exact original member "+s.index);
    exact(member(folder+"/SOURCE.lean.txt"),t.source,"literal held source "+s.index);
    exact(member(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"literal rejected type driver "+s.index);
    const qualified=read(D["held_qualified_"+s.index],"held non-adoptable original receipt "+s.index,member(folder+"/QUALIFIED_RECEIPT.json"));
    exact([qualified.index,qualified.module,qualified.source,qualified.original.status,qualified.original.candidate_object,qualified.usable_fresh_object],[s.index,t.module,t.source,"PASS",s.held_object,false],"held original source PASS remains outside qualification "+s.index);
    require(["REJECTED","TIMEOUT"].includes(qualified.imported_type_audit.status),"held imported type audit failed "+s.index);
    exact(qualified.status,"IMPORT_TYPE_AUDIT_"+qualified.imported_type_audit.status,"explicit held qualification failure "+s.index);
    exact(qualified.imported_type_audit.source,t.public_type_audit.source,"held type receipt original driver "+s.index);
    exact([qualified.imported_type_audit.original_subject_proof_recompilations,qualified.imported_type_audit.accepted_provider_source_invocations],[0,0],"no replay in held original type audit "+s.index);
    exact(qualified.original.printed_axioms.map(r=>r.declaration),t.audits,"complete held source audit order "+s.index);
    require(qualified.original.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"held source original standard axiom evidence "+s.index);
    require(!admissions.some(a=>a.index===s.index),"held source cannot enter provider list "+s.index);
    return{index:s.index,module:t.module,source:copy(t.source),object:copy(s.held_object),driver:copy(t.public_type_audit.source),required_public_types:t.public_type_audit.public_type_count,ordered_audits:copy(t.audits),source_receipt:member(folder+"/RECEIPT.json"),type_receipt:member(tf+"/RECEIPT.json"),qualified_receipt:member(folder+"/QUALIFIED_RECEIPT.json"),printed_source_axioms:copy(qualified.original.printed_axioms),original_run:copy(B.origin),disposition:copy(s),admitted:false,source_consumed:true,source_replay_authorized:false,qualification:"Original source PASS; imported type driver failure. Held outside provider authority; separate TYPE-ONLY qualification required."};
  });
  const sourceRejectedOnly=rejected.filter(s=>s.status==="SOURCE_REJECTED"||s.status==="SOURCE_TIMEOUT");
  exact({admitted:admissions.length,consumed:consumed.length,rejected:rejected.length,source_rejected:sourceRejectedOnly.length,held_source_objects:heldSourceObjects.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,public_types:admissions.reduce((n,r)=>n+r.public_types,0),ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),new_object_bytes:newBytes},B.actual_summary,"entire measured current observation partition without held-object admission");
  for(const admission of admissions)require(!union.providers.some(row=>row.module===admission.module||equal(row.source,admission.source)),"new current candidate disjoint from all208 qualified rows");
  const retainedHistories=Object.fromEntries(B.preserved_history_keys.map(key=>[key,copy(priorAdoption[key])]));
  exact([prior.providers.length+admissions.length,ledger.count+consumed.length],[totalProviders,ids.length],"derive actual208 successor and exact consumed-marker ledger");
  const prospectiveProviders=[...prior.providers,...admissions];
  exact(prospectiveProviders.slice(0,208),prior.providers,"all first208 complete rows remain literal");
  require(new Set(prospectiveProviders.map(r=>r.module)).size===prospectiveProviders.length,"no current qualified module replacement");
  exact(prospectiveProviders.reduce((n,r)=>n+r.object.bytes,0),119365528+newBytes,"derived prospective total original object bytes");
  return{schema:"P196_NATIVE40_ADOPTION_PREFLIGHT_CONTEXT_V1",status:"EXACT_ACTUAL_OBSERVATION_AND_LITERAL208_PREFIX_VALIDATED",audit,
    values,D,retained,plan,prior,ledger,priorAdoption,ratification39,union,
    obs,native,refs,rb,admissions,consumed,uninvoked,rejected,unresolved,notEntered,states,selectedEvidence,
    heldSourceObjects,sourceRejectedOnly,newBytes,totalProviders,ids,retainedHistories,prospectiveProviders,
    complete_partition:obs.complete_batch,actual_adopter_invocations:0};
}

const NATIVE42_ADOPTION_BINDINGS={
  "schema": "P196_FINITE196_NATIVE42_ADOPTION_BINDINGS_V1",
  "status": "ACTUAL_ORIGINAL_EVIDENCE_BOUND_PENDING_ROOT_DISTINCT_REVIEW_AND_SOLE_ADOPTER_CALL",
  "plan": {
    "git_blob": "b46b0107b7f1b1bc5f7c23512080dda600d17fd0",
    "bytes": 1124597,
    "sha256": "49ce8f7e75c4bb055b0fe759f3564177018911de87aff7387adf33e8e4746332"
  },
  "observer": {
    "git_blob": "91af4bca7989156e8fa464341bc9cc4d20827b0e",
    "bytes": 30537,
    "sha256": "ad02154d0e1c29137b136b2047b693d8da3bda4eb084b87f153f250b8d619ce5"
  },
  "observer_interface": {
    "git_blob": "b42042f584a41cacafe22d350594a8d0908933e9",
    "bytes": 14337,
    "sha256": "5334f6c39cbe7390f5f7de2f3d30ba8993e56dd43650be632b8823cf4169e5d9"
  },
  "observer_peer": {
    "git_blob": "9a25c9454564a2facbf287046191b7395bd74281",
    "bytes": 2079,
    "sha256": "fe911909a4020ab82e8a3f6032cda16590490d14d6d29fd639803d17827c5dd9"
  },
  "original_authority": {
    "adoption": {
      "git_blob": "b276ac1905e03f80bff725cf525a9a889fabb66d",
      "bytes": 186345,
      "sha256": "bd5e0b4b8180c20faec967a356d3974053dfce94bce595e2c36e6cd53f7ec776"
    },
    "current": {
      "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
      "bytes": 59705,
      "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
    },
    "providers": {
      "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
      "bytes": 1039165,
      "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
    },
    "ratification": {
      "git_blob": "c21e941b17b00ce3cb3aff229e74989cced9b706",
      "bytes": 3295,
      "sha256": "ca1e65ba032c4735772c58e3b7768f4d88c65bd1411a7fb69358788f11f967fe"
    }
  },
  "historical_native40_source": {
    "git_blob": "c8add407c58b97d48a774c44c03c6b31110ff151",
    "bytes": 673493,
    "sha256": "86f69f948cd37877406105c172e1882a25d9222f16a8a1f24a07758e0122cb36"
  },
  "historical_native40_bindings": {
    "git_blob": "778f0f8fa2302649a571027077d6aef8c43c2a73",
    "bytes": 61962,
    "sha256": "33622508484f052903e7e0b3ef297ba80efbc9742751eb16ea6bd14d5aa5c0bf"
  },
  "historical_native40_input_map": {
    "git_blob": "493beb595961ccc7f0d65e108588a6d4544889f1",
    "bytes": 31543,
    "sha256": "f08c575b16b8deaf1dfa32523c24892615b4a8d31bb65d04c2ca6bcfc5a624d6"
  },
  "retained_verifier": {
    "git_blob": "988c218cf48f2626ce3fe3161a3561c0dd506a90",
    "bytes": 662941,
    "sha256": "b61980ff41891e1aedb5a7fb9b023b0e3ab6fd27b2979e0d4e5d1f658fa61aec"
  },
  "original_provider_count": 211,
  "admission_base_provider_count": 211,
  "prior_exclusion_count": 1158,
  "prior_object_bytes": 120604416,
  "expected_counts": {
    "copied_providers": 211,
    "copied_object_bytes": 120604416,
    "new_sources": 6,
    "source_bytes": 98195,
    "drivers": 6,
    "driver_bytes": 13666,
    "public_types": 19,
    "ordered_audits": 19
  },
  "origin": {
    "run_id": 53290980470,
    "job_id": 165035133372,
    "head": "565d9561bfa842de20c3a27aaa20b37bd3a967cb",
    "stage": "38ced290daeb8d9066404419a3a6255e29955825",
    "attempt": 1,
    "run_number": 1
  },
  "actual_evidence": {
    "custody": {
      "git_blob": "6e2248bf5f0b31b69f5d844557c553b9931c3dbb",
      "bytes": 3898,
      "sha256": "8d20e89bda9675a4613634fa1bad518cd94a9e0715e43b806c4b336d81305ac0"
    },
    "original_log": {
      "git_blob": "2e6d91ae9107ea17712406375f2014b2089cdd42",
      "bytes": 25003,
      "sha256": "597f288635816819ad65cfd456e4e3f9c23fa27ed27b92789a0c5608084740d4"
    },
    "physical_commit": "7b1c72300be61392dda59bf551242be6a3cf3943"
  },
  "actual_physical_checkpoint": {
    "commit": "7b1c72300be61392dda59bf551242be6a3cf3943",
    "tree": "353eaa2a6f76f20dfc8ee220a8949b4534e4663f",
    "parent": "54507f507bf880cd35f4e7cbcd52a1377aac27e2",
    "paths": 87
  },
  "actual_companion_checkpoint": {
    "commit": "928ffcd0448fc67408240043bfb52bb6f499c345",
    "tree": "b33cf86d2e42522b4161e14794707eba672b2ed6",
    "parent": "a4a823d7abf5ceabaeec88807ad6dfcd8f383753",
    "paths": 215
  },
  "companion_role_paths": {
    "custody": "research/checkpoints/494839-finite196-native42/original/ROOT_CUSTODY.json",
    "member_readback": "research/checkpoints/494839-finite196-native42/original/WHOLE_MEMBER_READBACK.json",
    "raw_tree_metadata": "research/checkpoints/494839-finite196-native42/original/RAW_TREE_METADATA.json",
    "observer_peer": "research/checkpoints/494839-finite196-native42/observer/ROOT_BOUND_PEER.json",
    "observer_entry": "research/checkpoints/494839-finite196-native42/observer/ACTUAL_ENTRY.json",
    "observation": "research/checkpoints/494839-finite196-native42/observer/ACTUAL_RESULT.json",
    "observer_receipt": "research/checkpoints/494839-finite196-native42/observer/ACTUAL_RECEIPT.json",
    "observer_source": "research/checkpoints/494839-finite196-native42/observer/bound/OBSERVER.js",
    "plan": "research/checkpoints/494839-finite196-native42/observer/bound/PLAN.json",
    "observer_interface": "research/checkpoints/494839-finite196-native42/observer/bound/INTERFACE.json",
    "observer_input": "research/checkpoints/494839-finite196-native42/observer/bound/INPUT.json"
  },
  "actual_member_prefix": "research/checkpoints/494839-finite196-native42/original/",
  "actual_metadata_prefix": "research/checkpoints/494839-finite196-native42/",
  "observer_execution": {
    "actual_observer_invocations": 1,
    "complete_results": 1,
    "valid_results": 1,
    "original_job_log_requests": 1
  },
  "current_native42_publication_history": {
    "schema": "P196_NATIVE42_ACTUAL_PUBLICATION_HISTORY_V1",
    "status": "ACTUAL_SINGLE_PUBLICATION_COMPLETE",
    "publisher": {
      "git_blob": "535edc6f36a5a3df48eebe8b0b21fc380c86b201",
      "bytes": 5163,
      "sha256": "23c3261fce3cdf57af465f21d94039307afda6e223412d04d2d68f04103ee4b7"
    },
    "entry": {
      "git_blob": "709d27b650a70b172b395fbd52c32a224930f7c3",
      "bytes": 2028,
      "sha256": "e22281a470337a2362a5d9d5007e33376773457ed948c329865b8f259da7fd60"
    },
    "result": {
      "git_blob": "0edbd8f06b5af5537218d1be1c9e15400427c17f",
      "bytes": 349,
      "sha256": "dccbb52a7ad8874957991e14efbfa30bde818e3420c3ab379c66b5f1b5f887c6"
    },
    "separate_publisher_receipt": null,
    "separate_receipt_qualification": "Root supplied the exact entry and returned result; no separate publisher receipt exists.",
    "stage": {
      "commit": "38ced290daeb8d9066404419a3a6255e29955825",
      "tree": "4235f1558aa04c4137516af4a9c8716958454fea",
      "parent": "ff989d0fa033991500f80b43f0b0c0646d27261d",
      "paths": 40,
      "attempt": 1
    },
    "stage_readback": {
      "git_blob": "09d665082a4f547f556ff5cbb4a7d2b45a393de5",
      "bytes": 7627,
      "sha256": "d2dd20fd4bff3f6f8313ee9f1683b2ac19ed3b89fde610365912ec899be8ec98"
    },
    "head": "565d9561bfa842de20c3a27aaa20b37bd3a967cb",
    "activation": {
      "git_blob": "e49673e5cb883c1e128b814ea73215f39ed2966c",
      "bytes": 1248,
      "sha256": "2b9163bfb0327fc24728ee48a0629322d1fbf6b03efda5bf5ff3e0b50837f395"
    },
    "publisher_invocations": 1,
    "native_activations": 1,
    "automatic_retry": false
  },
  "actual_complete_validation_preflight": {
    "status": "PRIOR_ACTUAL_COMPLETE_PREDICATES_RETAINED_BY_LITERAL_FULL_FUNCTION",
    "checker": {
      "git_blob": "7f95d310cd158f7b22ca43396bb70e9f56bef589",
      "bytes": 22305,
      "sha256": "1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"
    },
    "input": {
      "git_blob": "b72ff5ced6b965354dd5bcd062937b00cf8dbede",
      "bytes": 122812,
      "sha256": "f5cf88580a2ae11b7a7faca39ca02b51cc8535a3dfe9293fab89a4b4ce01c4ee"
    },
    "workflow": {
      "git_blob": "56c0cc27182fd06cce40182c13ef248b9298d8e9",
      "bytes": 7220,
      "sha256": "b2b4e2cf5a21ab8bc5a99c0fec99a1281df6a4dd39e200069e7005c846f4468b"
    },
    "interface": {
      "git_blob": "d2858cd3864e818687f7ab1dfee75415974fee02",
      "bytes": 4854,
      "sha256": "85ec02ae15239f7ccee6affd03d6f4fc1318414acffb6afa4e0b2498436908a4"
    },
    "result": {
      "git_blob": "3d80c61a0837eecdddd68a95c0a125e0f58a5135",
      "bytes": 738837,
      "sha256": "f59a37e3b348f3d46511c8cb49173911a9f833ade7ab098942d1e6beea80b529"
    },
    "envelope": {
      "git_blob": "e4dbac606c091ca5d452b125703fc18036dc71bb",
      "bytes": 1585,
      "sha256": "f1020205f4fe75d4183571e0836673891c2d2c9fec1fa966ade6e094184d0be3"
    },
    "receipt": {
      "git_blob": "3046b2b98bbb5ecb1573d93cc4bc36d2924e1780",
      "bytes": 3953,
      "sha256": "1eafc3d0a46916ac106b6bd141162882c6b62637e044ac0a8113037643544bc2"
    },
    "exact_validated_controller": {
      "git_blob": "1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9",
      "bytes": 1101688,
      "sha256": "f4a1194bb40119bd9b73de79673775d3bcdd67639f61e9e0a19815c59f213d27"
    },
    "exact_current_controller": {
      "git_blob": "1633ba07cced23aa32f4491d12778960dd374425",
      "bytes": 1102842,
      "sha256": "b2658032b4068e34ed08185dbbfff2bd110e4f4be9011859d602a014a8f14910"
    },
    "exact_current_manifest": {
      "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
      "bytes": 235460,
      "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
    },
    "complete_raw_function": {
      "git_blob": "92f77b5be7d59f65165ee4646f174ddaca5a758c",
      "bytes": 1069351,
      "sha256": "6e7ffd0b03889674bd6a17c99242d694f4f3f387f26e31d59ce728a73dc0bc24"
    },
    "canonical_AST_function": {
      "git_blob": "8a55e7f12cfda71cad5352745aa204c0e51f90b3",
      "bytes": 1069349,
      "sha256": "57454a5f14bc0c00a62b2193abf057d736eafedd5819c7d8002a2936def45937"
    },
    "raw_vs_AST_projection": "Canonical AST source strips two trailing blank-line bytes; each exact pin is retained independently.",
    "predicate_sites": 1307,
    "require_evaluations": 4381,
    "duplicate_predicate_evaluation": false,
    "not_the_current_native_origin": true,
    "qualification": "The actual41 gate evaluated all predicates. Complete validate_inputs and its frozen manifest remain byte-literal in current42; transport alone changed. This is retained actual evidence, not a new predicate invocation."
  },
  "actual_syntax_preflight": {
    "required": true,
    "enforced_by_current_workflow": true,
    "complete_controller_AST_parse_before_module_entry": true,
    "complete_controller_compile_without_module_execution_before_module_entry": true,
    "current_native_execution_not_yet_observed": true,
    "qualification": "The isolated actual transport gate parsed and compiled complete old/current controllers without module execution. The current native workflow also performs full-controller syntax checks before module entry. No Native42 execution is assigned.",
    "transport_complete_controller_syntax_verified": true,
    "transport_result": {
      "git_blob": "c5c17062af689169a26cf351a47ec4134d899392",
      "bytes": 21934,
      "sha256": "8dddd804d9b06330b30d4f7077f941abcfa43cafd871071585ec80adf8275798"
    }
  },
  "actual_transport_preflight": {
    "status": "PASS_EXACT_BOUNDED_CONTENTS_AND_GIT_BLOB_TRANSPORT",
    "checker": {
      "git_blob": "7bfc2d4a8a95aa89a2973d08630b50a4e2f6c335",
      "bytes": 14169,
      "sha256": "dbbecf1ae4afb0fdb82a471b2cbe6cfc8ca869ccc128ce20547c328ad2db6ee4"
    },
    "input": {
      "git_blob": "3e889b389ae954e64ef2661694eac331ac6b0c6e",
      "bytes": 8489,
      "sha256": "ca44c74c7a3a0d54b41c4b76c854fb89bd054f8194076c30a8a95b8a34bf891f"
    },
    "workflow": {
      "git_blob": "d393fe49c21687b64bb115c87ded79122c1713fa",
      "bytes": 7889,
      "sha256": "2929080b298d7bb3ad717d2b15fc3f145db0c9f67aeffec53f854235f7466f72"
    },
    "result": {
      "git_blob": "c5c17062af689169a26cf351a47ec4134d899392",
      "bytes": 21934,
      "sha256": "8dddd804d9b06330b30d4f7077f941abcfa43cafd871071585ec80adf8275798"
    },
    "envelope": {
      "git_blob": "14e94f4a1a88adf3b932743417923073341cf1a6",
      "bytes": 4557,
      "sha256": "f1c8299b29937073e4da1208353ada16ff788efc875dce06045d72bf54d9ca78"
    },
    "origin": {
      "run_id": 53290627039,
      "head": "fec2ff2fd4f17dce1a5fba17ca681edc51ba2c72",
      "attempt": 1,
      "run_number": 1
    },
    "comparisons": 203,
    "findings": [],
    "execution": {
      "checker_invocations": 1,
      "extracted_content_at_calls": 14,
      "actual_transport_GET_calls": 3,
      "automatic_retries": 0,
      "controller_module_execution": 0,
      "controller_main": 0,
      "activation_guard": 0,
      "validate_inputs": 0,
      "provider_restore": 0,
      "runtime_install": 0,
      "Lean_source": 0,
      "Lean_type": 0,
      "observer": 0,
      "adopter": 0,
      "git_ref_changes": 0
    },
    "details": {
      "original_large_error": "Prepared stage file",
      "new_small": {
        "git_blob": "1df3bc2d127e1cc92b3eb146eca5d1253bad936e",
        "bytes": 1248,
        "sha256": "68d0ee1aac57c9b4668f28f2e19ae690d35b00a9f31293b9d55ab2de70a8596b"
      },
      "new_large": {
        "git_blob": "1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9",
        "bytes": 1101688,
        "sha256": "f4a1194bb40119bd9b73de79673775d3bcdd67639f61e9e0a19815c59f213d27"
      },
      "manifest": {
        "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
        "bytes": 235460,
        "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
      },
      "corrected_controller": {
        "git_blob": "1633ba07cced23aa32f4491d12778960dd374425",
        "bytes": 1102842,
        "sha256": "b2658032b4068e34ed08185dbbfff2bd110e4f4be9011859d602a014a8f14910"
      },
      "validation_function": {
        "git_blob": "8a55e7f12cfda71cad5352745aa204c0e51f90b3",
        "bytes": 1069349,
        "sha256": "57454a5f14bc0c00a62b2193abf057d736eafedd5819c7d8002a2936def45937"
      },
      "negative_identity_controls": 11,
      "complete_controller_AST_and_compile_without_execution": true,
      "selected_function_names": [
        "require",
        "sha",
        "blobsha",
        "check",
        "identity",
        "request",
        "api_json",
        "content_at"
      ]
    },
    "complete_original_evidence": [
      {
        "path": "ACTIVATE_EXACT.json",
        "pin": {
          "git_blob": "1df3bc2d127e1cc92b3eb146eca5d1253bad936e",
          "bytes": 1248,
          "sha256": "68d0ee1aac57c9b4668f28f2e19ae690d35b00a9f31293b9d55ab2de70a8596b"
        }
      },
      {
        "path": "CONTROLLER_EXACT.py",
        "pin": {
          "git_blob": "1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9",
          "bytes": 1101688,
          "sha256": "f4a1194bb40119bd9b73de79673775d3bcdd67639f61e9e0a19815c59f213d27"
        }
      },
      {
        "path": "NETWORK_CONTENTS_ACTIVATE.json",
        "pin": {
          "git_blob": "6e9fc43520135cd17accd84bbc8a970ea22bc845",
          "bytes": 3013,
          "sha256": "5605c2c070ed4c044e2e1ad3c408db3a264ce20f565ad749466d390bbce7a5c0"
        }
      },
      {
        "path": "NETWORK_CONTENTS_CONTROLLER.json",
        "pin": {
          "git_blob": "4183b6794e17edaac49d036f314ad0e735064344",
          "bytes": 1294,
          "sha256": "2f8c91a5f28a4e767b218db7685e30f1e513c378d715b34cceca97a633273f0e"
        }
      },
      {
        "path": "NETWORK_GIT_BLOB_CONTROLLER.json",
        "pin": {
          "git_blob": "c55b4cb3449e6fa4c3fb355701a4137510c85626",
          "bytes": 1518176,
          "sha256": "24a464dcb88d4e3e2d520fbd86c80f1ceacc02759b82db8a825bc71f61fe2652"
        }
      }
    ],
    "not_the_current_native_origin": true,
    "root_receipt": {
      "git_blob": "e6892124ec435546bac0a635fc1fa57d6f876bfd",
      "bytes": 5240,
      "sha256": "690a5763f159c2a528a9bf01dfe3c5e5f62eb34c99d2fe3a25fb779f8a41c0bb"
    }
  },
  "native41_zero_entry_history": {
    "status": "ORIGINAL_PRE_VALIDATION_TRANSPORT_FAILURE_ALL_SIX_UNENTERED",
    "origin": {
      "run_id": 53289161123,
      "job_id": 165029389202,
      "head": "760eb845c3f6718937ae1630773763734cc45d65",
      "stage": "be64ecc7dba8e9a4793262302cc0210603a711bd",
      "attempt": 1,
      "run_number": 1
    },
    "activation": {
      "git_blob": "1df3bc2d127e1cc92b3eb146eca5d1253bad936e",
      "bytes": 1248,
      "sha256": "68d0ee1aac57c9b4668f28f2e19ae690d35b00a9f31293b9d55ab2de70a8596b"
    },
    "result": {
      "git_blob": "f16df6090ca184fc7f1ef34919ae6ad197c94cb9",
      "bytes": 1107,
      "sha256": "69a757908eea78ae900950c19aa48f849b599aac05fcd335b2ed5c9292ec71d8"
    },
    "inventory": {
      "git_blob": "87fa320622a2f0f7106a49b33558c8d46dd6f172",
      "bytes": 726,
      "sha256": "c69e4d80ef40cd931b3532c292ef32447f62e3e59ad631d41ed73eed1cc185a3"
    },
    "failure": {
      "git_blob": "301f838c816c5bcc61f049825948a3582a6697c7",
      "bytes": 1143,
      "sha256": "dc3f16bbd0ff4062fed420cc759b3f5f013546b3e77fdecff9cef58df396413d"
    },
    "root_original_log_git_blob": "bf288894b26b6a0d70ec97467b13ace858ed6d95",
    "original_log_requests": 1,
    "controller_entries": 1,
    "validate_inputs": 0,
    "runtime": 0,
    "provider_restore": 0,
    "source_entries": 0,
    "type_entries": 0,
    "consumed": 0,
    "admitted": 0,
    "observer_invocations": 0,
    "adopter_invocations": 0,
    "root_closure": {
      "git_blob": "e3d08168b9655bb25213c8574e422f28e641f65f",
      "bytes": 7270,
      "sha256": "c78ba2303fb8a8ea9116990677809c97fd3994e844fa47466be97e813027f6ab"
    },
    "retained_authority": {
      "providers": {
        "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
        "bytes": 1039165,
        "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
      },
      "current": {
        "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
        "bytes": 59705,
        "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
      },
      "adoption": {
        "git_blob": "b276ac1905e03f80bff725cf525a9a889fabb66d",
        "bytes": 186345,
        "sha256": "bd5e0b4b8180c20faec967a356d3974053dfce94bce595e2c36e6cd53f7ec776"
      },
      "ratification": {
        "git_blob": "c21e941b17b00ce3cb3aff229e74989cced9b706",
        "bytes": 3295,
        "sha256": "ca1e65ba032c4735772c58e3b7768f4d88c65bd1411a7fb69358788f11f967fe"
      }
    },
    "exact_six_source_driver_pairs": [
      {
        "index": 0,
        "module": "P196.OriginalMotifScalarCoreMiddlePacket",
        "source": {
          "git_blob": "9e7bf7114a9bd4e491359a79dbbd82b9a3c5e1bf",
          "bytes": 15345,
          "sha256": "7af989fafc6e7ff399660aa4029122c8778cf76aa1c75bd578d785b57a53b06d"
        },
        "driver": {
          "git_blob": "73af77b818a68508f459481e2a78a7242c395983",
          "bytes": 1687,
          "sha256": "ea08ebfa5d4759b445a98946b4174b61a74c78e672c7e0daf30d71fdf6e6df5e"
        }
      },
      {
        "index": 1,
        "module": "P196.OriginalMotifScalarCoreUniformCuts",
        "source": {
          "git_blob": "e86d09fba5bdea516679a243ba87e8d25156a1bd",
          "bytes": 8396,
          "sha256": "c0de4449b1e78fb407be935a94633b40dfa2413017998dd72d7c62df6dbf3a9c"
        },
        "driver": {
          "git_blob": "cc10c2d89def41f63f94f9db0731da79fd29188a",
          "bytes": 1859,
          "sha256": "eb9aeffd7b4f069efa958e7fbb74b3478021e4e2605b7fed16750cb3d8b2fcf2"
        }
      },
      {
        "index": 2,
        "module": "P196.OriginalMotifScalarLeftStockPositive",
        "source": {
          "git_blob": "bbc9134b4a2bbf0dbccfaf3c81218bfa85d64b4e",
          "bytes": 15707,
          "sha256": "d512bcb6135ab37df96fea244d55de94df4a45917076b28feec5f01cee0ff45f"
        },
        "driver": {
          "git_blob": "04f934f4d2b03feb9f9404208d2fdce358661a57",
          "bytes": 1723,
          "sha256": "fb33624b2709f3defc0691b77a36576611d085633069fb3d3b5bbb14e3bf58b2"
        }
      },
      {
        "index": 3,
        "module": "P196.OriginalMotifScalarPrefixStrip",
        "source": {
          "git_blob": "fd08f0e3b755b5b7fc9236ea6e03cf5097a33c1c",
          "bytes": 23838,
          "sha256": "6c2d8cab6a1fefaf3c14e06d9dc537e6aa6ec698fdb758632c337ac5e690b25f"
        },
        "driver": {
          "git_blob": "f732a14454c5dcd7323f11af415de20d546b3d88",
          "bytes": 3814,
          "sha256": "31419da23c9a347a35dbe27dddfa1959e6cf5f18569db18598098563d46f11e1"
        }
      },
      {
        "index": 4,
        "module": "P196.OriginalMotifScalarPrefixMinimal",
        "source": {
          "git_blob": "445d52dfd105f995f017da5082bd09c272e3063e",
          "bytes": 13803,
          "sha256": "17cf9997cdd3acfdc3f4b47fff5c16bed58981654d4302b149836774b6db4396"
        },
        "driver": {
          "git_blob": "3e5f92d252bfd699c30d9f0e1fec379d0ce67519",
          "bytes": 2689,
          "sha256": "6f53d9d393864fc065d9d996820eba527eb7da10edcb40635ac626c586569a08"
        }
      },
      {
        "index": 5,
        "module": "P196.OriginalMotifScalarFlatRegenerationBoundary",
        "source": {
          "git_blob": "d9229c80caa3f744f070d78c7d75a7b9be20d6c0",
          "bytes": 21106,
          "sha256": "cd1790d3806d097666c9b19bc0e39144e8aec9ffc553b01625494fb0d5b496a5"
        },
        "driver": {
          "git_blob": "dbc065f3416d5f1e0ba5c1906bba282c150d4503",
          "bytes": 1894,
          "sha256": "94d08719943280429d99dc31987f251bd5d0c257a8c99ef1813e13e2adf69866"
        }
      }
    ],
    "no_native41_adoption_invented": true
  },
  "frozen_manifest_identity": {
    "schema": "P196_FINITE196_NATIVE41_MANIFEST_V1",
    "checkpoint_root": "research/checkpoints/494839-finite196-native41",
    "workflow_path": ".github/workflows/research-494839-finite196-native41-once.yml",
    "activation_path": "research/checkpoints/494839-finite196-native41/ACTIVATE.json",
    "manifest": {
      "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
      "bytes": 235460,
      "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
    },
    "execution_identity_separate": true
  },
  "observer_static_review": {
    "inverse": {
      "git_blob": "bebe9b83e1bd70c42f554cff83b8562fe1b11c69",
      "bytes": 58452,
      "sha256": "3d6f7243df065858fb63dbd8d5401ca70daa066b5636af5f8b836861af0402a5"
    },
    "checker": {
      "git_blob": "4b677e468ba9c4cb1a9e3f3e4a030aace591e232",
      "bytes": 17786,
      "sha256": "3f9e1ab47915c55789e5834a3a45cec4b5b2842c3cc48deb08d7c16536646792"
    },
    "input_map": {
      "git_blob": "4a54d6be632e28250048468b1b216e312040381b",
      "bytes": 6124,
      "sha256": "50c77c0dcf4f2189f11585ba20e1d1e3ffd9d8b1f32e64f653de4f69197d3ccd"
    },
    "checks": {
      "git_blob": "f2fecd5514b7022fe9803ec489843d98aa168ced",
      "bytes": 77004,
      "sha256": "15e7e3d0e3acf506c4264285319842fcba0f8ba20851f00b391020fbbc0a4960"
    }
  },
  "control_publisher": {
    "git_blob": "535edc6f36a5a3df48eebe8b0b21fc380c86b201",
    "bytes": 5163,
    "sha256": "23c3261fce3cdf57af465f21d94039307afda6e223412d04d2d68f04103ee4b7"
  },
  "actual_summary": {
    "admitted": 3,
    "consumed": 5,
    "rejected": 2,
    "source_rejected": 2,
    "held_source_objects": 0,
    "uninvoked": 1,
    "unresolved": 0,
    "no_source_entry": 0,
    "public_types": 9,
    "ordered_audits": 9,
    "new_object_bytes": 3095504
  },
  "derived_dimensions": {
    "providers": 214,
    "exclusions": 1163,
    "new_admissions": 3,
    "new_bytes": 3095504
  },
  "preserved_history_keys": [
    "prior_native32_observer_history",
    "prior_native33_zero_entry_history",
    "prior_native34_observer_execution",
    "prior_native34_ratification",
    "prior_native34_closed_routes",
    "prior_native34_data_adopter_history",
    "prior_native34_publication_history",
    "prior_native35_zero_entry_history",
    "prior_native36_zero_entry_history",
    "historical_native34_input",
    "prior_native37_observer_execution",
    "prior_native37_ratification",
    "prior_native37_closed_routes",
    "prior_native37_data_adopter_history",
    "prior_native37_publication_history",
    "prior_native37_complete_validation_preflight",
    "historical_native37_input",
    "historical_native37_input_map",
    "historical_native37_input_readback",
    "prior_native32_observer_execution",
    "prior_native32_ratification",
    "prior_native32_data_adopter_history",
    "prior_native32_publication_history",
    "prior_native31_observer_execution",
    "prior_native31_ratification",
    "prior_native31_data_adopter_history",
    "prior_native31_publication_history",
    "prior_native30_observer_execution",
    "prior_native30_ratification",
    "prior_native30_data_adopter_history",
    "prior_native30_publication_history",
    "prior_native29_observer_execution",
    "prior_native29_ratification",
    "prior_native29_data_adopter_history",
    "prior_native29_publication_history",
    "prior_native28_observer_execution",
    "prior_native28_ratification",
    "prior_native28_data_adopter_history",
    "prior_native28_publication_history",
    "prior_native27_observer_execution",
    "prior_native27_ratification",
    "prior_native27_data_adopter_history",
    "prior_native27_publication_history",
    "prior_native26_observer_execution",
    "prior_native26_ratification",
    "prior_native26_data_adopter_history",
    "prior_native26_publication_history",
    "prior_native24_observer_execution",
    "prior_native24_ratification",
    "prior_native24_data_adopter_history",
    "prior_native24_publication_history",
    "prior_native25_zero_entry_history",
    "prior_native23_observer_execution",
    "prior_native23_ratification",
    "prior_native23_publication_history",
    "prior_native22_observer_execution",
    "prior_native22_ratification",
    "prior_native21_observer_execution",
    "prior_native21_ratification",
    "prior_native20_observer_execution",
    "prior_native20_ratification",
    "prior_native19_observer_execution",
    "prior_native19_ratification",
    "prior_native18_observer_execution",
    "prior_native18_ratification",
    "prior_native17_observer_execution",
    "prior_native17_ratification",
    "prior_native16_observer_execution",
    "prior_native16_observer_error_history",
    "prior_native16_ratification",
    "prior_native12_adoption",
    "prior_held_base_safety_adoption",
    "historical_native11_pre_entry",
    "prior_actual203",
    "prior_current1146",
    "prior_native38_adoption",
    "prior_native38_ratification",
    "prior_native38_observer_execution",
    "prior_native38_observer_result",
    "prior_native38_actual_observer_receipt",
    "prior_native38_data_adopter_history",
    "prior_native38_publication_history",
    "prior_native38_complete_validation_preflight",
    "prior_native38_syntax_only_preflight",
    "prior_native38_closed_routes",
    "historical_native38_source",
    "historical_native38_bindings",
    "historical_native38_input_map",
    "prior_actual205",
    "prior_held_type_adoption",
    "prior_held_type_ratification",
    "prior_held_type_actual_receipt",
    "prior_held_type_actual_entry",
    "prior_held_type_actual_result",
    "prior_held_type_peer",
    "prior_held_type_postcheck",
    "prior_held_type_observer_history",
    "prior_held_type_ratification_record",
    "prior_provider_scopes_unchanged",
    "prior_actual208",
    "prior_current1152",
    "prior_native39_adoption",
    "prior_native39_ratification",
    "prior_native39_ratification_record",
    "prior_native39_observer_execution",
    "prior_native39_observer_result",
    "prior_native39_actual_observer_entry",
    "prior_native39_actual_observer_receipt",
    "prior_native39_data_adopter_history",
    "prior_native39_publication_history",
    "prior_native39_complete_validation_preflight",
    "prior_native39_syntax_only_preflight",
    "prior_native39_original_execution_authority",
    "prior_native39_concurrent_held_qualification_union",
    "prior_native39_plan_closed_route_snapshot",
    "historical_native39_source",
    "historical_native39_bindings",
    "historical_native39_input_map",
    "native40_route_owner"
  ],
  "records": {
    "prior_ratification": {
      "schema": "P196_ROOT_ACTUAL211_AUTHORITY_RATIFICATION_V1",
      "status": "ROOT_RATIFIED_ACTUAL40_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL208",
      "actual_authority": {
        "adoption": {
          "git_blob": "b276ac1905e03f80bff725cf525a9a889fabb66d",
          "bytes": 186345,
          "sha256": "bd5e0b4b8180c20faec967a356d3974053dfce94bce595e2c36e6cd53f7ec776"
        },
        "current": {
          "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
          "bytes": 59705,
          "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
        },
        "providers": {
          "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
          "bytes": 1039165,
          "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
        }
      },
      "prior_actual208": {
        "providers": {
          "git_blob": "5c02bc85ea89d156b13a87a9adda8f4354e00a81",
          "bytes": 1022569,
          "sha256": "3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44"
        },
        "current": {
          "git_blob": "7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e",
          "bytes": 59061,
          "sha256": "ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103"
        },
        "adoption": {
          "git_blob": "8843d99bc6258ca00f6188f90d9ddbd5f164b9b7",
          "bytes": 168480,
          "sha256": "9d77e512c9e06849136ba54ba19438739706c437722ab059adfa7e15431434bc"
        },
        "ratification": {
          "git_blob": "145036d268356df02364348933ddbc81fd285c4a",
          "bytes": 3110,
          "sha256": "05ff7619a70ef80882446906be8b7533527677b7c34837a8ccaaa42f0e4a6860"
        },
        "providers_count": 208,
        "current_source_exclusions": 1152,
        "total_object_bytes": 119365528,
        "status": "ACTUAL_ROOT_RATIFIED"
      },
      "original_runtime208": {
        "git_blob": "5c02bc85ea89d156b13a87a9adda8f4354e00a81",
        "bytes": 1022569,
        "sha256": "3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44"
      },
      "actual_observer_result": {
        "git_blob": "ebd40e9b9b7684f8f64ef842c79088ce66d51990",
        "bytes": 98346,
        "sha256": "ac1ba58a305f82d026836e3890154a943f55add605fb0032eba5505205da4984"
      },
      "actual_adopter_entry": {
        "git_blob": "f37f506a827841a6b0335103b99de96d57e6274d",
        "bytes": 2005,
        "sha256": "23d6d08f0ed888beb8ac9e0810aab6e6dbf097ac3e515cbfc07bfe0312625f86"
      },
      "actual_adopter_result": {
        "git_blob": "c2552bd04038dd861ebe454fb96ee0fd69cb349f",
        "bytes": 2866949,
        "sha256": "f79c68327d4d9d7fbad23a06ff83d3a528c3a62bd9b23a1446c5497048be8fd8"
      },
      "actual_adopter_receipt": {
        "git_blob": "acd2fba177116f5b7ca0e4014b11eab0dddb6d44",
        "bytes": 2568,
        "sha256": "51874fde21d5f0182ad6ed333888c3f5b531f0c6168cafd84368ca1a84735bee"
      },
      "postcheck": {
        "git_blob": "fb8e8293da81a96296bfdab56cd2fea8f67e1896",
        "bytes": 3070,
        "sha256": "5f14994743028d378e37148b48aaf867df3924bdf951f95c9ce5611884b5af35"
      },
      "providers": 211,
      "total_object_bytes": 120604416,
      "current_source_exclusions": 1158,
      "new_admissions": 3,
      "new_consumptions": 6,
      "first208_complete_rows_literal": true,
      "failed_sources_not_admitted": true,
      "uninvoked_Minimal_not_consumed": true,
      "all_original_execution_provenance_retained": true,
      "original196": "OPEN",
      "unrestricted_original_all_N_DFA": "OPEN",
      "no_original_endpoint_or_compiler_replay": true
    },
    "prior_adopter_entry": {
      "schema": "P196_ROOT_NATIVE40_DATA_ADOPTER_ENTRY_V1",
      "status": "ENTERING_EXACT_CURRENT_DATA_ADOPTER_ONCE",
      "source": {
        "git_blob": "c8add407c58b97d48a774c44c03c6b31110ff151",
        "bytes": 673493,
        "sha256": "86f69f948cd37877406105c172e1882a25d9222f16a8a1f24a07758e0122cb36"
      },
      "bindings": {
        "git_blob": "778f0f8fa2302649a571027077d6aef8c43c2a73",
        "bytes": 61962,
        "sha256": "33622508484f052903e7e0b3ef297ba80efbc9742751eb16ea6bd14d5aa5c0bf"
      },
      "input_map": {
        "git_blob": "493beb595961ccc7f0d65e108588a6d4544889f1",
        "bytes": 31543,
        "sha256": "f08c575b16b8deaf1dfa32523c24892615b4a8d31bb65d04c2ca6bcfc5a624d6"
      },
      "interface": {
        "git_blob": "9530a8df48027540710ccb0c175ef259fe97ee5f",
        "bytes": 8379,
        "sha256": "aee9be0b5b5e8431ed9854509a456456e74a9dc74f88e5c541c5c169bec4f9f0"
      },
      "root_peer": {
        "git_blob": "cd67230b1e2c79dae47d0d8534fbfa64d0c09c3c",
        "bytes": 3038,
        "sha256": "18d3bd09eb62a4d4e8f94201dc3d81a3aa45362db0492e45ddaaff009f908c91"
      },
      "actual_observer_result": {
        "git_blob": "ebd40e9b9b7684f8f64ef842c79088ce66d51990",
        "bytes": 98346,
        "sha256": "ac1ba58a305f82d026836e3890154a943f55add605fb0032eba5505205da4984"
      },
      "actual208": {
        "git_blob": "5c02bc85ea89d156b13a87a9adda8f4354e00a81",
        "bytes": 1022569,
        "sha256": "3e7904a52266c8a76b6d8e3cdbe7133393c0ebe650685ad9e11d534aae107f44"
      },
      "current1152": {
        "git_blob": "7d02bcb0d94b4e1d0e65c79e0851f84ddafd679e",
        "bytes": 59061,
        "sha256": "ef40159c79d46ccf037d3dc2ab6ff9577d9f296ea1a044148711d83002fc3103"
      },
      "physical_preparation": {
        "commit": "443c221b8193bdeb302e1e7abd7087df1b8069c1",
        "readback": {
          "git_blob": "6839808dbb7e498946d5f6d0d17af4d7f970f60a",
          "bytes": 16452,
          "sha256": "12bee3374356e1aba3fe5e3813ed6c6b5d1049eb4b1c32e197254185e204231d"
        }
      },
      "invocation_number": 1,
      "automatic_retry_allowed": false,
      "source_or_type_compilation": 0,
      "original_endpoint_requests": 0
    },
    "prior_adopter_receipt": {
      "schema": "P196_ROOT_NATIVE40_DATA_ADOPTER_RECEIPT_V1",
      "status": "ACTUAL_DATA_ADOPTER_COMPLETED_ONCE_DOCUMENTS_VERIFIED",
      "source": {
        "git_blob": "c8add407c58b97d48a774c44c03c6b31110ff151",
        "bytes": 673493,
        "sha256": "86f69f948cd37877406105c172e1882a25d9222f16a8a1f24a07758e0122cb36"
      },
      "input_map": {
        "git_blob": "493beb595961ccc7f0d65e108588a6d4544889f1",
        "bytes": 31543,
        "sha256": "f08c575b16b8deaf1dfa32523c24892615b4a8d31bb65d04c2ca6bcfc5a624d6"
      },
      "entry": {
        "git_blob": "f37f506a827841a6b0335103b99de96d57e6274d",
        "bytes": 2005,
        "sha256": "23d6d08f0ed888beb8ac9e0810aab6e6dbf097ac3e515cbfc07bfe0312625f86"
      },
      "result": {
        "git_blob": "c2552bd04038dd861ebe454fb96ee0fd69cb349f",
        "bytes": 2866949,
        "sha256": "f79c68327d4d9d7fbad23a06ff83d3a528c3a62bd9b23a1446c5497048be8fd8"
      },
      "root_peer": {
        "git_blob": "cd67230b1e2c79dae47d0d8534fbfa64d0c09c3c",
        "bytes": 3038,
        "sha256": "18d3bd09eb62a4d4e8f94201dc3d81a3aa45362db0492e45ddaaff009f908c91"
      },
      "postcheck": {
        "git_blob": "fb8e8293da81a96296bfdab56cd2fea8f67e1896",
        "bytes": 3070,
        "sha256": "5f14994743028d378e37148b48aaf867df3924bdf951f95c9ce5611884b5af35"
      },
      "documents": {
        "adoption": {
          "git_blob": "b276ac1905e03f80bff725cf525a9a889fabb66d",
          "bytes": 186345,
          "sha256": "bd5e0b4b8180c20faec967a356d3974053dfce94bce595e2c36e6cd53f7ec776"
        },
        "current": {
          "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
          "bytes": 59705,
          "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
        },
        "providers": {
          "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
          "bytes": 1039165,
          "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
        }
      },
      "counts": {
        "original_runtime_providers": 208,
        "prior_providers": 208,
        "admitted": 3,
        "providers": 211,
        "entered": 6,
        "rejected": 3,
        "source_rejected": 3,
        "held_source_objects": 0,
        "held_source_object_bytes": 0,
        "uninvoked": 1,
        "unresolved": 0,
        "no_source_entry": 0,
        "exclusions": 1158,
        "new_public_types": 6,
        "new_ordered_audits": 6,
        "total_object_bytes": 120604416,
        "held_source_consumption_delta": 0
      },
      "validation": {
        "current_comparisons": 1197,
        "current_findings": [],
        "retained_native39_complete_validation": true
      },
      "actual_data_adopter_invocations": 1,
      "observer_native_source_type_original_endpoint_replays": 0,
      "automatic_retry_allowed": false
    },
    "prior_adopter_peer": {
      "schema": "P196_ROOT_FINITE196_NATIVE40_ADOPTER_PEER_V1",
      "status": "ROOT_DISTINCT_REVIEW_CLOSED_BEFORE_SOLE_ACTUAL_CALL",
      "source": {
        "git_blob": "c8add407c58b97d48a774c44c03c6b31110ff151",
        "bytes": 673493,
        "sha256": "86f69f948cd37877406105c172e1882a25d9222f16a8a1f24a07758e0122cb36"
      },
      "bindings": {
        "git_blob": "778f0f8fa2302649a571027077d6aef8c43c2a73",
        "bytes": 61962,
        "sha256": "33622508484f052903e7e0b3ef297ba80efbc9742751eb16ea6bd14d5aa5c0bf"
      },
      "inverse": {
        "git_blob": "d755e27470956ab0dfb2c85aaf939150b8a44658",
        "bytes": 199310,
        "sha256": "8beedd77a646b44711cef67fc0a88b1485825d72fdb844d4f9199722570ce8f7"
      },
      "input_map": {
        "git_blob": "493beb595961ccc7f0d65e108588a6d4544889f1",
        "bytes": 31543,
        "sha256": "f08c575b16b8deaf1dfa32523c24892615b4a8d31bb65d04c2ca6bcfc5a624d6"
      },
      "static_checker": {
        "git_blob": "caa027a350833ed870881b08ae5a1e846b09110d",
        "bytes": 36819,
        "sha256": "808615a33733b7cd126a16ce72fef23565f747b0a497ced0a24aaf3cbe81463d"
      },
      "static_input_map": {
        "git_blob": "41a287c2cbb0a015459ec950cfb7a23071a5b33d",
        "bytes": 8728,
        "sha256": "9da966fe539cd54359f2ed09507c273a9bef724ed2a4d5ddf96a393d1865e12c"
      },
      "checks": {
        "git_blob": "02df2c2453eaf688de42e1e17a87458856d202d6",
        "bytes": 118608,
        "sha256": "7fb8a79bb8e2fd83a475a38d79d38b51be7d2f99fdcff215161dc63becba962b"
      },
      "static_comparisons": 1114,
      "independent_joins": {
        "git_blob": "ca0a592615d0fb81c715cc73262fb46197cc74bf",
        "bytes": 1160,
        "sha256": "87df36e94ac3429bf7ccf7ff93b43f3cdca635a7d08fddd5b71c6759fa9cc65d"
      },
      "comparisons": 1127,
      "findings": [],
      "whole_documents": {
        "unique": 143,
        "all_whole_read": true,
        "current_roles": 31,
        "retained_roles": 108
      },
      "physical_companion": {
        "commit": "e768108f306f24cd925a786567de0baed3019fa1",
        "readback": {
          "git_blob": "f0e4fa71e98464b8a8524a5e183f418ce3ae155d",
          "bytes": 27386,
          "sha256": "bc2477cf7ce193bd4fd4949326681a1a37350f5b2898c1c901a3cf4c0dfbf75b"
        }
      },
      "scope": {
        "retained_validation_prefix": "Literal550553 bytes; old Native39 output constructor excluded.",
        "generic_gate": "Only five exact authority cardinality/label edits; source/type/object/axiom/partial gates remain literal.",
        "current_custody": "Whole original72 members, actual observer929/0, exact original208 authority and complete compact receipts; scope remains data-only.",
        "constructor": "Appends only exact3actual source/type candidates, preserves all208 complete provider rows and99historical fields, records6consumed/3rejected/1uninvoked separately. Derived211/current1158 is prospective until actual call and ratification.",
        "external_actions": "No tools, compiler, provider rebuild, original endpoint, observer, publisher or ref action."
      },
      "execution": {
        "actual_adopter": 0,
        "retained_validator": 0,
        "observer": 0,
        "native": 0,
        "source": 0,
        "type": 0,
        "original_endpoints": 0
      }
    },
    "prior_adopter_postcheck": {
      "schema": "P196_ROOT_NATIVE40_DATA_ADOPTER_POSTCHECK_V1",
      "comparisons": 29,
      "findings": [],
      "checks": [
        {
          "name": "actual result whole identity",
          "pass": true
        },
        {
          "name": "adoption whole bytes",
          "pass": true
        },
        {
          "name": "adoption exact JSON",
          "pass": true
        },
        {
          "name": "current whole bytes",
          "pass": true
        },
        {
          "name": "current exact JSON",
          "pass": true
        },
        {
          "name": "providers whole bytes",
          "pass": true
        },
        {
          "name": "providers exact JSON",
          "pass": true
        },
        {
          "name": "first208 full rows literal",
          "pass": true
        },
        {
          "name": "actual new dimensions",
          "pass": true
        },
        {
          "name": "actual full types",
          "pass": true
        },
        {
          "name": "actual original object sum",
          "pass": true
        },
        {
          "name": "exact consumed union",
          "pass": true
        },
        {
          "name": "uninvoked Minimal stays unconsumed",
          "pass": true
        },
        {
          "name": "actual candidate tuple P196.OriginalMotifScalarCoreProjection",
          "pass": true
        },
        {
          "name": "actual complete ordered audits P196.OriginalMotifScalarCoreProjection",
          "pass": true
        },
        {
          "name": "no unjustified printed axioms P196.OriginalMotifScalarCoreProjection",
          "pass": true
        },
        {
          "name": "original object whole bytes retained P196.OriginalMotifScalarCoreProjection",
          "pass": true
        },
        {
          "name": "actual candidate tuple P196.OriginalMotifScalarProductiveEscape",
          "pass": true
        },
        {
          "name": "actual complete ordered audits P196.OriginalMotifScalarProductiveEscape",
          "pass": true
        },
        {
          "name": "no unjustified printed axioms P196.OriginalMotifScalarProductiveEscape",
          "pass": true
        },
        {
          "name": "original object whole bytes retained P196.OriginalMotifScalarProductiveEscape",
          "pass": true
        },
        {
          "name": "actual candidate tuple P196.OriginalMotifScalarSuffixCycleCountermodel",
          "pass": true
        },
        {
          "name": "actual complete ordered audits P196.OriginalMotifScalarSuffixCycleCountermodel",
          "pass": true
        },
        {
          "name": "no unjustified printed axioms P196.OriginalMotifScalarSuffixCycleCountermodel",
          "pass": true
        },
        {
          "name": "original object whole bytes retained P196.OriginalMotifScalarSuffixCycleCountermodel",
          "pass": true
        },
        {
          "name": "actual validation clean",
          "pass": true
        },
        {
          "name": "actual observer identity",
          "pass": true
        },
        {
          "name": "actual provider links",
          "pass": true
        },
        {
          "name": "actual current links",
          "pass": true
        }
      ],
      "actual_result": {
        "git_blob": "c2552bd04038dd861ebe454fb96ee0fd69cb349f",
        "bytes": 2866949,
        "sha256": "f79c68327d4d9d7fbad23a06ff83d3a528c3a62bd9b23a1446c5497048be8fd8"
      },
      "source_compiler_invocations": 0,
      "original_endpoint_requests": 0
    },
    "observer_peer": {
      "schema": "P196_ROOT_NATIVE42_BOUND_OBSERVER_PEER_V1",
      "status": "CLOSED_EXACT_ACTUAL_ORIGIN_READY_FOR_SOLE_OBSERVER_ENTRY",
      "source": {
        "git_blob": "91af4bca7989156e8fa464341bc9cc4d20827b0e",
        "bytes": 30537,
        "sha256": "ad02154d0e1c29137b136b2047b693d8da3bda4eb084b87f153f250b8d619ce5"
      },
      "plan": {
        "git_blob": "b46b0107b7f1b1bc5f7c23512080dda600d17fd0",
        "bytes": 1124597,
        "sha256": "49ce8f7e75c4bb055b0fe759f3564177018911de87aff7387adf33e8e4746332"
      },
      "input": {
        "git_blob": "50cf3ae75fe56c2b01c94bc6a3efbcbf99185e29",
        "bytes": 41468,
        "sha256": "52459c29ef050ab006850b88912fe8febf686f226fa4575fb7bfae1310623f0c"
      },
      "whole_inverse": {
        "git_blob": "bebe9b83e1bd70c42f554cff83b8562fe1b11c69",
        "bytes": 58452,
        "sha256": "3d6f7243df065858fb63dbd8d5401ca70daa066b5636af5f8b836861af0402a5"
      },
      "checker": {
        "git_blob": "4b677e468ba9c4cb1a9e3f3e4a030aace591e232",
        "bytes": 17786,
        "sha256": "3f9e1ab47915c55789e5834a3a45cec4b5b2842c3cc48deb08d7c16536646792"
      },
      "input_map": {
        "git_blob": "4a54d6be632e28250048468b1b216e312040381b",
        "bytes": 6124,
        "sha256": "50c77c0dcf4f2189f11585ba20e1d1e3ffd9d8b1f32e64f653de4f69197d3ccd"
      },
      "author_checks": {
        "git_blob": "f2fecd5514b7022fe9803ec489843d98aa168ced",
        "bytes": 77004,
        "sha256": "15e7e3d0e3acf506c4264285319842fcba0f8ba20851f00b391020fbbc0a4960"
      },
      "comparisons": 813,
      "findings": [],
      "Root_result_equal_author": true,
      "original_custody": {
        "git_blob": "6e2248bf5f0b31b69f5d844557c553b9931c3dbb",
        "bytes": 3898,
        "sha256": "8d20e89bda9675a4613634fa1bad518cd94a9e0715e43b806c4b336d81305ac0"
      },
      "physical_checkpoint": "7b1c72300be61392dda59bf551242be6a3cf3943",
      "readMember": "Only65 exact current cached member bodies; binary decoded from CP801 exact paths. No original endpoint requests.",
      "source_delta": "Only EXPECTED_PLAN changes from complete unbound observer. All source/type/command/axiom/member gates unchanged.",
      "actual_observer_invocations": 0,
      "actual_adopter_invocations": 0
    },
    "observer_entry": {
      "schema": "P196_ROOT_NATIVE42_OBSERVER_ENTRY_V1",
      "status": "SOLE_ACTUAL_OBSERVER_ENTRY_AUTHORIZED",
      "source": {
        "git_blob": "91af4bca7989156e8fa464341bc9cc4d20827b0e",
        "bytes": 30537,
        "sha256": "ad02154d0e1c29137b136b2047b693d8da3bda4eb084b87f153f250b8d619ce5"
      },
      "plan": {
        "git_blob": "b46b0107b7f1b1bc5f7c23512080dda600d17fd0",
        "bytes": 1124597,
        "sha256": "49ce8f7e75c4bb055b0fe759f3564177018911de87aff7387adf33e8e4746332"
      },
      "input": {
        "git_blob": "50cf3ae75fe56c2b01c94bc6a3efbcbf99185e29",
        "bytes": 41468,
        "sha256": "52459c29ef050ab006850b88912fe8febf686f226fa4575fb7bfae1310623f0c"
      },
      "peer": {
        "git_blob": "9a25c9454564a2facbf287046191b7395bd74281",
        "bytes": 2079,
        "sha256": "fe911909a4020ab82e8a3f6032cda16590490d14d6d29fd639803d17827c5dd9"
      },
      "custody": {
        "git_blob": "6e2248bf5f0b31b69f5d844557c553b9931c3dbb",
        "bytes": 3898,
        "sha256": "8d20e89bda9675a4613634fa1bad518cd94a9e0715e43b806c4b336d81305ac0"
      },
      "origin": {
        "run_id": 53290980470,
        "job_id": 165035133372,
        "head": "565d9561bfa842de20c3a27aaa20b37bd3a967cb"
      },
      "member_count": 65,
      "member_bytes": 3922783,
      "member_source": "Root complete cached bodies from immutable CP801",
      "prior_observer_entries": 0,
      "automatic_reentry_allowed": false,
      "source_compiler_invocations": 0,
      "original_endpoint_requests": 0
    },
    "observer_receipt": {
      "schema": "P196_ROOT_NATIVE42_OBSERVER_RECEIPT_V1",
      "entry": {
        "git_blob": "0897ff55220517a4d35a484bd76daa4edbfe4aa0",
        "bytes": 1393,
        "sha256": "ac44dfe783171eaaabdeba51d638df92f434bbb3613e3cce5697fad030050a91"
      },
      "source": {
        "git_blob": "91af4bca7989156e8fa464341bc9cc4d20827b0e",
        "bytes": 30537,
        "sha256": "ad02154d0e1c29137b136b2047b693d8da3bda4eb084b87f153f250b8d619ce5"
      },
      "plan": {
        "git_blob": "b46b0107b7f1b1bc5f7c23512080dda600d17fd0",
        "bytes": 1124597,
        "sha256": "49ce8f7e75c4bb055b0fe759f3564177018911de87aff7387adf33e8e4746332"
      },
      "input": {
        "git_blob": "50cf3ae75fe56c2b01c94bc6a3efbcbf99185e29",
        "bytes": 41468,
        "sha256": "52459c29ef050ab006850b88912fe8febf686f226fa4575fb7bfae1310623f0c"
      },
      "result": {
        "git_blob": "a2b437bff702fae39230f190e12f436d0a321880",
        "bytes": 91368,
        "sha256": "507376dd8b20c296eed68ac40f3c5aca3358770dcab4c8fa7af8007df33ee8ff"
      },
      "actual_observer_invocations": 1,
      "readMember_calls": 65,
      "original_endpoint_requests": 0,
      "source_compiler_invocations": 0,
      "status": "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",
      "findings": []
    },
    "current_publication_entry": {
      "schema": "P196_ROOT_NATIVE42_PUBLISHER_ENTRY_V1",
      "status": "ENTERING_ONCE",
      "publisher": {
        "git_blob": "535edc6f36a5a3df48eebe8b0b21fc380c86b201",
        "bytes": 5163,
        "sha256": "23c3261fce3cdf57af465f21d94039307afda6e223412d04d2d68f04103ee4b7"
      },
      "entry": "activateFinite196Native42()",
      "controller": {
        "git_blob": "1633ba07cced23aa32f4491d12778960dd374425",
        "bytes": 1102842,
        "sha256": "b2658032b4068e34ed08185dbbfff2bd110e4f4be9011859d602a014a8f14910"
      },
      "manifest": {
        "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
        "bytes": 235460,
        "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
      },
      "workflow": {
        "git_blob": "5ce93b6dd05672ef5721cb0350346533a65a9cee",
        "bytes": 3115,
        "sha256": "992653d94285f14aa64cf8b8790d05c8438d3b3f8fdda3e8b2d0cb75fd58de1c"
      },
      "peer": {
        "git_blob": "881061f6c5b2b1c4d4b775c9f781babd0e13487d",
        "bytes": 3314,
        "sha256": "9c34b9467341bb82015c10a09a11ed1a589d1aafcc1ea34f1bc9cd06b48eae7c"
      },
      "release": {
        "git_blob": "295306239d892e9e96dbd863cc5e0fb760f309f5",
        "bytes": 2098,
        "sha256": "f3dd0af1cb1f50cd82b2eb63d40f9b885c7976a540a4cbfa98e6ebc448cacb7e"
      },
      "stage": {
        "commit": "38ced290daeb8d9066404419a3a6255e29955825",
        "tree": "4235f1558aa04c4137516af4a9c8716958454fea",
        "parent": "ff989d0fa033991500f80b43f0b0c0646d27261d",
        "paths": 40,
        "attempt": 1
      },
      "stage_readback": {
        "git_blob": "09d665082a4f547f556ff5cbb4a7d2b45a393de5",
        "bytes": 7627,
        "sha256": "d2dd20fd4bff3f6f8313ee9f1683b2ac19ed3b89fde610365912ec899be8ec98"
      },
      "transport": {
        "git_blob": "e6892124ec435546bac0a635fc1fa57d6f876bfd",
        "bytes": 5240,
        "sha256": "690a5763f159c2a528a9bf01dfe3c5e5f62eb34c99d2fe3a25fb779f8a41c0bb"
      },
      "original41_noentry": {
        "git_blob": "e3d08168b9655bb25213c8574e422f28e641f65f",
        "bytes": 7270,
        "sha256": "c78ba2303fb8a8ea9116990677809c97fd3994e844fa47466be97e813027f6ab"
      },
      "automatic_retry": false
    },
    "current_publication_result": {
      "parent": "38ced290daeb8d9066404419a3a6255e29955825",
      "commit": "565d9561bfa842de20c3a27aaa20b37bd3a967cb",
      "activation": {
        "git_blob": "e49673e5cb883c1e128b814ea73215f39ed2966c",
        "bytes": 1248,
        "sha256": "2b9163bfb0327fc24728ee48a0629322d1fbf6b03efda5bf5ff3e0b50837f395"
      },
      "checks": 6,
      "ref": {
        "success": true
      }
    },
    "current_release": {
      "schema": "P196_ROOT_NATIVE42_RELEASE_V1",
      "status": "ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH",
      "controller": {
        "git_blob": "1633ba07cced23aa32f4491d12778960dd374425",
        "bytes": 1102842,
        "sha256": "b2658032b4068e34ed08185dbbfff2bd110e4f4be9011859d602a014a8f14910"
      },
      "manifest": {
        "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
        "bytes": 235460,
        "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
      },
      "workflow": {
        "git_blob": "5ce93b6dd05672ef5721cb0350346533a65a9cee",
        "bytes": 3115,
        "sha256": "992653d94285f14aa64cf8b8790d05c8438d3b3f8fdda3e8b2d0cb75fd58de1c"
      },
      "publisher": {
        "git_blob": "535edc6f36a5a3df48eebe8b0b21fc380c86b201",
        "bytes": 5163,
        "sha256": "23c3261fce3cdf57af465f21d94039307afda6e223412d04d2d68f04103ee4b7"
      },
      "peer": {
        "git_blob": "881061f6c5b2b1c4d4b775c9f781babd0e13487d",
        "bytes": 3314,
        "sha256": "9c34b9467341bb82015c10a09a11ed1a589d1aafcc1ea34f1bc9cd06b48eae7c"
      },
      "actual_transport": {
        "git_blob": "e6892124ec435546bac0a635fc1fa57d6f876bfd",
        "bytes": 5240,
        "sha256": "690a5763f159c2a528a9bf01dfe3c5e5f62eb34c99d2fe3a25fb779f8a41c0bb"
      },
      "retained_actual_data_gate": {
        "git_blob": "3046b2b98bbb5ecb1573d93cc4bc36d2924e1780",
        "bytes": 3953,
        "sha256": "1eafc3d0a46916ac106b6bd141162882c6b62637e044ac0a8113037643544bc2"
      },
      "original41_noentry": {
        "git_blob": "e3d08168b9655bb25213c8574e422f28e641f65f",
        "bytes": 7270,
        "sha256": "c78ba2303fb8a8ea9116990677809c97fd3994e844fa47466be97e813027f6ab"
      },
      "counts": {
        "copied_providers": 211,
        "copied_object_bytes": 120604416,
        "new_sources": 6,
        "source_bytes": 98195,
        "drivers": 6,
        "driver_bytes": 13666,
        "public_types": 19,
        "ordered_audits": 19
      },
      "source_invocations_authorized": 6,
      "imported_type_checks_authorized": 6,
      "public_types": 19,
      "ordered_axiom_audits": 19,
      "prior_provider_compiler_invocations_authorized": 0,
      "automatic_retry_allowed": false,
      "publisher_entry": "activateFinite196Native42()"
    },
    "current_control_peer": {
      "schema": "P196_ROOT_NATIVE42_COMPLETE_CONTROL_PEER_V1",
      "status": "CLOSED_COMPACT_FINITE196_NATIVE42_CONTROL",
      "subject": {
        "controller": {
          "git_blob": "1633ba07cced23aa32f4491d12778960dd374425",
          "bytes": 1102842,
          "sha256": "b2658032b4068e34ed08185dbbfff2bd110e4f4be9011859d602a014a8f14910"
        },
        "manifest": {
          "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
          "bytes": 235460,
          "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
        },
        "workflow": {
          "git_blob": "5ce93b6dd05672ef5721cb0350346533a65a9cee",
          "bytes": 3115,
          "sha256": "992653d94285f14aa64cf8b8790d05c8438d3b3f8fdda3e8b2d0cb75fd58de1c"
        },
        "publisher": {
          "git_blob": "535edc6f36a5a3df48eebe8b0b21fc380c86b201",
          "bytes": 5163,
          "sha256": "23c3261fce3cdf57af465f21d94039307afda6e223412d04d2d68f04103ee4b7"
        }
      },
      "checks": {
        "git_blob": "7c50c26365a15ec05f460896dabbb74e702ff55b",
        "bytes": 14768,
        "sha256": "866c02db8450633b8f908f70aa505dd222ca2d976d992d5547a5e15e5552e95f"
      },
      "checker": {
        "git_blob": "e4ffe49c1ea2f741eead29a542bb645af9a58b9f",
        "bytes": 12696,
        "sha256": "823ec055118e971cbfc72379c3f97ce9f1aceae42a4fcd75d394890cbda66e96"
      },
      "input_map": {
        "git_blob": "63084fc898bf51a506ad005a38895fe2914e78c2",
        "bytes": 4821,
        "sha256": "2799cf91b6b9c8f3c359b0167e61d48b3d3288a6da0a85ad83adb495fc1d63c0"
      },
      "comparisons": 143,
      "findings": [],
      "exact_author_result": true,
      "additional_root_delta": {
        "git_blob": "23fd655bf031beb05b328d8b46680a7d6a56a55a",
        "bytes": 4195,
        "sha256": "71380391daa098bc37f8fd9c82097d080300f6c015eda22b457775764ea2a3de"
      },
      "complete_inverse": {
        "git_blob": "d614d840255629ac0da9da4b149e67233ab303eb",
        "bytes": 60435,
        "sha256": "bb782005d58c0f103172590cf4f8c14ed86717ca33bb251c5f9bff0adfad6a00"
      },
      "retained_complete_controls_peer": {
        "git_blob": "7887ec8eeb302f8ab4a8fb03dce03daa2672a4be",
        "bytes": 4663,
        "sha256": "a9ef778d8cd7ddac1a09f321f7850748eb199c0abc08f93089d15e08939ba3ff"
      },
      "retained_complete_actual_data_gate": {
        "git_blob": "3046b2b98bbb5ecb1573d93cc4bc36d2924e1780",
        "bytes": 3953,
        "sha256": "1eafc3d0a46916ac106b6bd141162882c6b62637e044ac0a8113037643544bc2"
      },
      "actual_transport": {
        "git_blob": "e6892124ec435546bac0a635fc1fa57d6f876bfd",
        "bytes": 5240,
        "sha256": "690a5763f159c2a528a9bf01dfe3c5e5f62eb34c99d2fe3a25fb779f8a41c0bb"
      },
      "original41_noentry": {
        "git_blob": "e3d08168b9655bb25213c8574e422f28e641f65f",
        "bytes": 7270,
        "sha256": "c78ba2303fb8a8ea9116990677809c97fd3994e844fa47466be97e813027f6ab"
      },
      "counts": {
        "copied_providers": 211,
        "copied_object_bytes": 120604416,
        "new_sources": 6,
        "source_bytes": 98195,
        "drivers": 6,
        "driver_bytes": 13666,
        "public_types": 19,
        "ordered_audits": 19
      },
      "publisher_entry": "activateFinite196Native42()",
      "source_or_type_invocations": 0,
      "qualification": "Bounded transport and execution-route successor; exact manifest and all six unentered source/type pairs retained. Every other implementation, complete data validation, resource limit, audit and source/type gate is literal. Actual Lean execution authorized but not yet claimed."
    },
    "complete_validation_receipt": {
      "schema": "P196_ROOT_NATIVE41_COMPLETE_DATA_GATE_RECEIPT_V1",
      "status": "ACTUAL_COMPLETE_PINNED_DATA_VALIDATION_PASS",
      "original": {
        "run": 53288269252,
        "job": 165026576381,
        "head": "d55cb34742edf01f9262c4beb5d91d61253444f0",
        "log": {
          "git_blob": "2097ccd525cf445f5c85174eb6b6c0b3ff51de0a",
          "bytes": 13533,
          "sha256": "46c535306f9a95deebb472f26cb1a7b024b4efca490afff44563adf8750fa376"
        },
        "log_entry": {
          "git_blob": "53d53df5c1390eccfc945fc6cbca4af4e234c41f",
          "bytes": 248,
          "sha256": "7739977430f1768c3fa84b24159942055c108e403382fb05ee68b57d34aee68a"
        },
        "envelope": {
          "git_blob": "e4dbac606c091ca5d452b125703fc18036dc71bb",
          "bytes": 1585,
          "sha256": "f1020205f4fe75d4183571e0836673891c2d2c9fec1fa966ade6e094184d0be3"
        }
      },
      "checker": {
        "git_blob": "7f95d310cd158f7b22ca43396bb70e9f56bef589",
        "bytes": 22305,
        "sha256": "1363ac6f581303fc7a5b729b131c19f1f2bf59035905b13efb5b7cfee8b61c19"
      },
      "input": {
        "git_blob": "b72ff5ced6b965354dd5bcd062937b00cf8dbede",
        "bytes": 122812,
        "sha256": "f5cf88580a2ae11b7a7faca39ca02b51cc8535a3dfe9293fab89a4b4ce01c4ee"
      },
      "result": {
        "git_blob": "3d80c61a0837eecdddd68a95c0a125e0f58a5135",
        "bytes": 738837,
        "sha256": "f59a37e3b348f3d46511c8cb49173911a9f833ade7ab098942d1e6beea80b529"
      },
      "stdout": {
        "git_blob": "aa884da5088fe1f38fd1e783a2eed62e3d61a3ff",
        "bytes": 236,
        "sha256": "24c7a661834191e2bee173c146765974c9f1e89b22201de0a36ec18b0da72a29"
      },
      "stderr": {
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "controller": {
        "git_blob": "1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9",
        "bytes": 1101688,
        "sha256": "f4a1194bb40119bd9b73de79673775d3bcdd67639f61e9e0a19815c59f213d27"
      },
      "manifest": {
        "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
        "bytes": 235460,
        "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
      },
      "whole_documents": 400,
      "document_bytes": 54142539,
      "require_sites": 1307,
      "visited_require_sites": 1307,
      "require_evaluations": 4381,
      "blob_calls": 409,
      "unique_requested_documents": 373,
      "checks": [
        {
          "name": "envelope matches original marker",
          "pass": true
        },
        {
          "name": "original run identity",
          "pass": true
        },
        {
          "name": "exact controller",
          "pass": true
        },
        {
          "name": "exact manifest",
          "pass": true
        },
        {
          "name": "exact harness input",
          "pass": true
        },
        {
          "name": "actual validation returned",
          "pass": true
        },
        {
          "name": "zero findings",
          "pass": true
        },
        {
          "name": "all predicate sites visited",
          "pass": true
        },
        {
          "name": "offline exact cache",
          "pass": true
        },
        {
          "name": "single data invocation",
          "pass": true
        },
        {
          "name": "no subject execution",
          "pass": true
        },
        {
          "name": "independent static replay exact",
          "pass": true
        },
        {
          "name": "fixed source counts",
          "pass": true
        }
      ],
      "findings": [],
      "execution": {
        "data_only_checker_invocations": 1,
        "extracted_validate_inputs_invocations": 1,
        "whole_controller_module_execution": 0,
        "controller_main_invocations": 0,
        "runtime_installs": 0,
        "provider_restores": 0,
        "source_compiler_invocations": 0,
        "imported_type_compiler_invocations": 0,
        "original_endpoint_requests": 0,
        "observer_invocations": 0,
        "adopter_invocations": 0,
        "publisher_invocations": 0
      },
      "qualification": "The whole controller was AST-parsed; only selected exact functions were AST-compiled and validate_inputs executed. Full controller compilation is separately required by the native bootstrap.",
      "automatic_retry": false
    },
    "original_log_entry": {
      "schema": "P196_NATIVE42_ORIGINAL_LOG_ENTRY_V1",
      "run_id": 53290980470,
      "job_id": 165035133372,
      "head": "565d9561bfa842de20c3a27aaa20b37bd3a967cb",
      "stage": "38ced290daeb8d9066404419a3a6255e29955825",
      "status": "TERMINAL_ORIGINAL_LOG_ACQUISITION_AUTHORIZED",
      "prior_requests": 0,
      "repeat_allowed": false
    },
    "transport_receipt": {
      "schema": "P196_ROOT_NATIVE42_TRANSPORT_RECEIPT_V1",
      "status": "ACTUAL_EXACT_TRANSPORT_PASS",
      "origin": {
        "run_id": 53290627039,
        "head": "fec2ff2fd4f17dce1a5fba17ca681edc51ba2c72",
        "attempt": 1,
        "run_number": 1
      },
      "job": 165034007914,
      "log": {
        "git_blob": "0fe04c77ebfd3976959573a4115800d66587391b",
        "bytes": 16711,
        "sha256": "6e4b1c318230b6b3ea6b7d4a3d0c8410a8899ebaaca1753e8b6f49cc7ab68de4"
      },
      "log_entry": {
        "git_blob": "5115ae0cb4d21e57eb2588180d1c36aed60dcf9a",
        "bytes": 248,
        "sha256": "9ddbe5e3881fc0f73bd48ac8325f769ddb8c666aec9e9f3ed0d4ac773a568f1d"
      },
      "envelope": {
        "git_blob": "14e94f4a1a88adf3b932743417923073341cf1a6",
        "bytes": 4557,
        "sha256": "f1c8299b29937073e4da1208353ada16ff788efc875dce06045d72bf54d9ca78"
      },
      "result": {
        "git_blob": "c5c17062af689169a26cf351a47ec4134d899392",
        "bytes": 21934,
        "sha256": "8dddd804d9b06330b30d4f7077f941abcfa43cafd871071585ec80adf8275798"
      },
      "stdout": {
        "git_blob": "6ec806683e755aa9e4ca669facdf914cc011695b",
        "bytes": 463,
        "sha256": "307b2f58103c9da71250aa3d87d2431cf571772873736149ce5f42f55704e1bd"
      },
      "stderr": {
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "checker": {
        "git_blob": "7bfc2d4a8a95aa89a2973d08630b50a4e2f6c335",
        "bytes": 14169,
        "sha256": "dbbecf1ae4afb0fdb82a471b2cbe6cfc8ca869ccc128ce20547c328ad2db6ee4"
      },
      "input": {
        "git_blob": "3e889b389ae954e64ef2661694eac331ac6b0c6e",
        "bytes": 8489,
        "sha256": "ca44c74c7a3a0d54b41c4b76c854fb89bd054f8194076c30a8a95b8a34bf891f"
      },
      "evidence": [
        {
          "path": "ACTIVATE_EXACT.json",
          "pin": {
            "git_blob": "1df3bc2d127e1cc92b3eb146eca5d1253bad936e",
            "bytes": 1248,
            "sha256": "68d0ee1aac57c9b4668f28f2e19ae690d35b00a9f31293b9d55ab2de70a8596b"
          }
        },
        {
          "path": "CONTROLLER_EXACT.py",
          "pin": {
            "git_blob": "1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9",
            "bytes": 1101688,
            "sha256": "f4a1194bb40119bd9b73de79673775d3bcdd67639f61e9e0a19815c59f213d27"
          }
        },
        {
          "path": "NETWORK_CONTENTS_ACTIVATE.json",
          "pin": {
            "git_blob": "6e9fc43520135cd17accd84bbc8a970ea22bc845",
            "bytes": 3013,
            "sha256": "5605c2c070ed4c044e2e1ad3c408db3a264ce20f565ad749466d390bbce7a5c0"
          }
        },
        {
          "path": "NETWORK_CONTENTS_CONTROLLER.json",
          "pin": {
            "git_blob": "4183b6794e17edaac49d036f314ad0e735064344",
            "bytes": 1294,
            "sha256": "2f8c91a5f28a4e767b218db7685e30f1e513c378d715b34cceca97a633273f0e"
          }
        },
        {
          "path": "NETWORK_GIT_BLOB_CONTROLLER.json",
          "pin": {
            "git_blob": "c55b4cb3449e6fa4c3fb355701a4137510c85626",
            "bytes": 1518176,
            "sha256": "24a464dcb88d4e3e2d520fbd86c80f1ceacc02759b82db8a825bc71f61fe2652"
          }
        }
      ],
      "actual_comparisons": 203,
      "root_comparisons": 14,
      "checks": [
        {
          "name": "original envelope",
          "pass": true
        },
        {
          "name": "origin",
          "pass": true
        },
        {
          "name": "checker/input",
          "pass": true
        },
        {
          "name": "actual pass",
          "pass": true
        },
        {
          "name": "seven whole inputs",
          "pass": true
        },
        {
          "name": "five evidence files",
          "pass": true
        },
        {
          "name": "three GET calls",
          "pass": true
        },
        {
          "name": "eleven negative controls",
          "pass": true
        },
        {
          "name": "original error reproduced",
          "pass": true
        },
        {
          "name": "controller and validation text",
          "pass": true
        },
        {
          "name": "no native action",
          "pass": true
        },
        {
          "name": "complete static exact",
          "pass": true
        },
        {
          "name": "raw evidence whole read",
          "pass": true
        },
        {
          "name": "large omitted response",
          "pass": true
        }
      ],
      "findings": [],
      "execution": {
        "checker_invocations": 1,
        "extracted_content_at_calls": 14,
        "actual_transport_GET_calls": 3,
        "automatic_retries": 0,
        "controller_module_execution": 0,
        "controller_main": 0,
        "activation_guard": 0,
        "validate_inputs": 0,
        "provider_restore": 0,
        "runtime_install": 0,
        "Lean_source": 0,
        "Lean_type": 0,
        "observer": 0,
        "adopter": 0,
        "git_ref_changes": 0
      },
      "retained_data_gate": {
        "git_blob": "3046b2b98bbb5ecb1573d93cc4bc36d2924e1780",
        "bytes": 3953,
        "sha256": "1eafc3d0a46916ac106b6bd141162882c6b62637e044ac0a8113037643544bc2"
      },
      "raw_validation_slice": {
        "git_blob": "92f77b5be7d59f65165ee4646f174ddaca5a758c",
        "bytes": 1069351,
        "sha256": "6e7ffd0b03889674bd6a17c99242d694f4f3f387f26e31d59ce728a73dc0bc24"
      },
      "AST_validation_source": {
        "git_blob": "8a55e7f12cfda71cad5352745aa204c0e51f90b3",
        "bytes": 1069349,
        "sha256": "57454a5f14bc0c00a62b2193abf057d736eafedd5819c7d8002a2936def45937"
      },
      "projection_note": "Complete raw function slice includes trailing blank lines; AST source text uses rstrip plus newline. Both exact old/new comparisons passed.",
      "automatic_retry": false
    },
    "native41_zero_custody": {
      "schema": "P196_ROOT_NATIVE41_PRE_SOURCE_FAILURE_CUSTODY_V1",
      "status": "CLOSED_ORIGINAL_NO_SOURCE_OR_TYPE_ENTRY",
      "origin": {
        "run": 53289161123,
        "job": 165029389202,
        "head": "760eb845c3f6718937ae1630773763734cc45d65",
        "attempt": 1,
        "run_number": 1
      },
      "controller": {
        "git_blob": "1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9",
        "bytes": 1101688,
        "sha256": "f4a1194bb40119bd9b73de79673775d3bcdd67639f61e9e0a19815c59f213d27"
      },
      "manifest": {
        "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
        "bytes": 235460,
        "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
      },
      "original_log": {
        "git_blob": "bf288894b26b6a0d70ec97467b13ace858ed6d95",
        "bytes": 9599,
        "sha256": "ffece7e8cf105d856784c9ea83401c9875fbd7caaddb03314c2c8bd922c8d00e"
      },
      "original_log_entry": {
        "git_blob": "a60095cfe42e69865d225b896ee17de32975294f",
        "bytes": 238,
        "sha256": "17a4e738a77c3aa8f39fca5accd1a4b0d053d48bb7691424e82f9f4cf671e82e"
      },
      "original_result": {
        "git_blob": "f16df6090ca184fc7f1ef34919ae6ad197c94cb9",
        "bytes": 1107,
        "sha256": "69a757908eea78ae900950c19aa48f849b599aac05fcd335b2ed5c9292ec71d8"
      },
      "original_inventory": {
        "git_blob": "87fa320622a2f0f7106a49b33558c8d46dd6f172",
        "bytes": 726,
        "sha256": "c69e4d80ef40cd931b3532c292ef32447f62e3e59ad631d41ed73eed1cc185a3"
      },
      "original_failure": {
        "git_blob": "301f838c816c5bcc61f049825948a3582a6697c7",
        "bytes": 1143,
        "sha256": "dc3f16bbd0ff4062fed420cc759b3f5f013546b3e77fdecff9cef58df396413d"
      },
      "raw_tree": "3651d90e76e6345e08a0370c15aaa569589d81ea",
      "all_original_files": [
        {
          "path": "CONTROLLER_FAILURE.json",
          "pin": {
            "git_blob": "301f838c816c5bcc61f049825948a3582a6697c7",
            "bytes": 1143,
            "sha256": "dc3f16bbd0ff4062fed420cc759b3f5f013546b3e77fdecff9cef58df396413d"
          }
        }
      ],
      "original_file_count": 1,
      "original_bytes": 1143,
      "complete_controller_AST_parse_and_compile": "PASS_IN_ORIGINAL_BOOTSTRAP_WITHOUT_EXECUTION",
      "actual_failure_stage": "activation_guard prepared CONTROLLER.py content retrieval",
      "failure": "Prepared stage file",
      "source_selection": [
        {
          "index": 0,
          "module": "P196.OriginalMotifScalarCoreMiddlePacket",
          "source": {
            "git_blob": "9e7bf7114a9bd4e491359a79dbbd82b9a3c5e1bf",
            "bytes": 15345,
            "sha256": "7af989fafc6e7ff399660aa4029122c8778cf76aa1c75bd578d785b57a53b06d"
          },
          "driver": {
            "git_blob": "73af77b818a68508f459481e2a78a7242c395983",
            "bytes": 1687,
            "sha256": "ea08ebfa5d4759b445a98946b4174b61a74c78e672c7e0daf30d71fdf6e6df5e"
          },
          "status": "UNENTERED_BEFORE_VALIDATE_INPUTS",
          "source_compiler_invocations": 0,
          "imported_type_compiler_invocations": 0
        },
        {
          "index": 1,
          "module": "P196.OriginalMotifScalarCoreUniformCuts",
          "source": {
            "git_blob": "e86d09fba5bdea516679a243ba87e8d25156a1bd",
            "bytes": 8396,
            "sha256": "c0de4449b1e78fb407be935a94633b40dfa2413017998dd72d7c62df6dbf3a9c"
          },
          "driver": {
            "git_blob": "cc10c2d89def41f63f94f9db0731da79fd29188a",
            "bytes": 1859,
            "sha256": "eb9aeffd7b4f069efa958e7fbb74b3478021e4e2605b7fed16750cb3d8b2fcf2"
          },
          "status": "UNENTERED_BEFORE_VALIDATE_INPUTS",
          "source_compiler_invocations": 0,
          "imported_type_compiler_invocations": 0
        },
        {
          "index": 2,
          "module": "P196.OriginalMotifScalarLeftStockPositive",
          "source": {
            "git_blob": "bbc9134b4a2bbf0dbccfaf3c81218bfa85d64b4e",
            "bytes": 15707,
            "sha256": "d512bcb6135ab37df96fea244d55de94df4a45917076b28feec5f01cee0ff45f"
          },
          "driver": {
            "git_blob": "04f934f4d2b03feb9f9404208d2fdce358661a57",
            "bytes": 1723,
            "sha256": "fb33624b2709f3defc0691b77a36576611d085633069fb3d3b5bbb14e3bf58b2"
          },
          "status": "UNENTERED_BEFORE_VALIDATE_INPUTS",
          "source_compiler_invocations": 0,
          "imported_type_compiler_invocations": 0
        },
        {
          "index": 3,
          "module": "P196.OriginalMotifScalarPrefixStrip",
          "source": {
            "git_blob": "fd08f0e3b755b5b7fc9236ea6e03cf5097a33c1c",
            "bytes": 23838,
            "sha256": "6c2d8cab6a1fefaf3c14e06d9dc537e6aa6ec698fdb758632c337ac5e690b25f"
          },
          "driver": {
            "git_blob": "f732a14454c5dcd7323f11af415de20d546b3d88",
            "bytes": 3814,
            "sha256": "31419da23c9a347a35dbe27dddfa1959e6cf5f18569db18598098563d46f11e1"
          },
          "status": "UNENTERED_BEFORE_VALIDATE_INPUTS",
          "source_compiler_invocations": 0,
          "imported_type_compiler_invocations": 0
        },
        {
          "index": 4,
          "module": "P196.OriginalMotifScalarPrefixMinimal",
          "source": {
            "git_blob": "445d52dfd105f995f017da5082bd09c272e3063e",
            "bytes": 13803,
            "sha256": "17cf9997cdd3acfdc3f4b47fff5c16bed58981654d4302b149836774b6db4396"
          },
          "driver": {
            "git_blob": "3e5f92d252bfd699c30d9f0e1fec379d0ce67519",
            "bytes": 2689,
            "sha256": "6f53d9d393864fc065d9d996820eba527eb7da10edcb40635ac626c586569a08"
          },
          "status": "UNENTERED_BEFORE_VALIDATE_INPUTS",
          "source_compiler_invocations": 0,
          "imported_type_compiler_invocations": 0
        },
        {
          "index": 5,
          "module": "P196.OriginalMotifScalarFlatRegenerationBoundary",
          "source": {
            "git_blob": "d9229c80caa3f744f070d78c7d75a7b9be20d6c0",
            "bytes": 21106,
            "sha256": "cd1790d3806d097666c9b19bc0e39144e8aec9ffc553b01625494fb0d5b496a5"
          },
          "driver": {
            "git_blob": "dbc065f3416d5f1e0ba5c1906bba282c150d4503",
            "bytes": 1894,
            "sha256": "94d08719943280429d99dc31987f251bd5d0c257a8c99ef1813e13e2adf69866"
          },
          "status": "UNENTERED_BEFORE_VALIDATE_INPUTS",
          "source_compiler_invocations": 0,
          "imported_type_compiler_invocations": 0
        }
      ],
      "source_compiler_invocations": 0,
      "imported_type_compiler_invocations": 0,
      "validate_inputs_invocations_in_native_run": 0,
      "provider_restores": 0,
      "runtime_installs": 0,
      "observer_invocations": 0,
      "adopter_invocations": 0,
      "unchanged_authority": {
        "providers": {
          "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
          "bytes": 1039165,
          "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
        },
        "current": {
          "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
          "bytes": 59705,
          "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
        },
        "providers_count": 211,
        "current_exclusions": 1158
      },
      "repair_scope": "Exact-commit contents metadata may omit inline data for the 1,101,688-byte controller. Retrieve its exact Git blob with bounded size and identity checks; retain all expected-pin validation and source/type gates.",
      "documentation": "https://docs.github.com/en/rest/repos/contents#get-repository-content",
      "no_replay_of_original41": true,
      "automatic_retry": false,
      "qualification": "No source or type outcome exists. All six planned Lean pairs remain unentered; the unchanged current authority gains no provider and no exclusion."
    }
  },
  "current_custody_record": {
    "schema": "P196_ROOT_NATIVE42_ORIGINAL_CUSTODY_V1",
    "status": "COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING",
    "origin": {
      "run_id": 53290980470,
      "job_id": 165035133372,
      "head": "565d9561bfa842de20c3a27aaa20b37bd3a967cb",
      "stage": "38ced290daeb8d9066404419a3a6255e29955825",
      "attempt": 1,
      "run_number": 1
    },
    "run": {
      "git_blob": "1c2d53855fa92f10061c8f1f029c7d580ee42c9c",
      "bytes": 12558,
      "sha256": "1e9845a39b39e125fceb89d908ba8d0d009bab0791842b48896dec8e5c955f7c"
    },
    "jobs": {
      "git_blob": "3b2a1d3d9ccae3322aad2c80bcbd256e337a0ef9",
      "bytes": 1081,
      "sha256": "ca57d7f13912cedd97865a45f38beb9419f1681bd0bd6df6369ffed1c6313dec"
    },
    "result": {
      "git_blob": "881a11c73d7370cba576471b7e525980e143b38f",
      "bytes": 1110,
      "sha256": "25a9825630804187d227ec2f3712af2f7729057bfc5f82366240b8af80bf7de1"
    },
    "inventory": {
      "git_blob": "480a5a6da8135cebcdeb1f6bfabe0841c8513876",
      "bytes": 16960,
      "sha256": "129f51e49bb866d429b2a222198940de9035887377e346c08ed6e3a2f9b0552c"
    },
    "activation_published": {
      "git_blob": "e49673e5cb883c1e128b814ea73215f39ed2966c",
      "bytes": 1248,
      "sha256": "2b9163bfb0327fc24728ee48a0629322d1fbf6b03efda5bf5ff3e0b50837f395"
    },
    "activation_saved": {
      "git_blob": "528a25259e701220d54142160ca0b25848bf2117",
      "bytes": 1248,
      "sha256": "47eb3133ab103c55915f1c68710ec334773818a2390a144027048cca0f8c8eb4"
    },
    "activation_values_equal": true,
    "original_log": {
      "git_blob": "2e6d91ae9107ea17712406375f2014b2089cdd42",
      "bytes": 25003,
      "sha256": "597f288635816819ad65cfd456e4e3f9c23fa27ed27b92789a0c5608084740d4"
    },
    "original_log_requests": 1,
    "log_entry": {
      "git_blob": "78d9f2f33587f641d64012b1e17f43465f650f8b",
      "bytes": 324,
      "sha256": "8130f5974c2550dabd80827d64019db02bab9be5322b2b9187334a33c13b9821"
    },
    "member_readback": {
      "git_blob": "dedd4500ab0435a352ba912438798415c40a6647",
      "bytes": 26125,
      "sha256": "73c37850b7d87e9272cabf3d19bccc4c37e56da58662644797b82c31898add01"
    },
    "current_members": 65,
    "current_bytes": 3922783,
    "raw_tree": "53588401e1cc7f9e05adad17223f9b2afc923592",
    "physical_checkpoint": {
      "commit": "7b1c72300be61392dda59bf551242be6a3cf3943",
      "tree": "353eaa2a6f76f20dfc8ee220a8949b4534e4663f",
      "parent": "54507f507bf880cd35f4e7cbcd52a1377aac27e2",
      "prefix": "research/checkpoints/494839-finite196-native42/original"
    },
    "physical_readback": {
      "git_blob": "96ca1e51e52157739b39f91d66004739e41220c2",
      "bytes": 16979,
      "sha256": "92ceb2b3902222a2f6c4043ba00ffdfb2d970e34532ca85be92c10f99b007417"
    },
    "prior_provider_compiler_invocations": 0,
    "source_compiler_invocations": 5,
    "imported_type_compiler_invocations": 3,
    "source_and_full_type_passes": 3,
    "public_types_passed": 9,
    "rejected_source_count": 2,
    "uninvoked_source_count": 1,
    "current_authority": {
      "adoption": {
        "git_blob": "b276ac1905e03f80bff725cf525a9a889fabb66d",
        "bytes": 186345,
        "sha256": "bd5e0b4b8180c20faec967a356d3974053dfce94bce595e2c36e6cd53f7ec776"
      },
      "current": {
        "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
        "bytes": 59705,
        "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
      },
      "providers": {
        "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
        "bytes": 1039165,
        "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
      },
      "ratification": {
        "git_blob": "c21e941b17b00ce3cb3aff229e74989cced9b706",
        "bytes": 3295,
        "sha256": "ca1e65ba032c4735772c58e3b7768f4d88c65bd1411a7fb69358788f11f967fe"
      },
      "providers_count": 211,
      "current_source_exclusions": 1158,
      "total_object_bytes": 120604416,
      "status": "ACTUAL_ROOT_RATIFIED"
    },
    "admissions_claimed": 0,
    "findings": []
  },
  "document_pins": {
    "prior_providers": {
      "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
      "bytes": 1039165,
      "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
    },
    "prior_consumption": {
      "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
      "bytes": 59705,
      "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
    },
    "prior_adoption": {
      "git_blob": "b276ac1905e03f80bff725cf525a9a889fabb66d",
      "bytes": 186345,
      "sha256": "bd5e0b4b8180c20faec967a356d3974053dfce94bce595e2c36e6cd53f7ec776"
    },
    "prior_ratification": {
      "git_blob": "c21e941b17b00ce3cb3aff229e74989cced9b706",
      "bytes": 3295,
      "sha256": "ca1e65ba032c4735772c58e3b7768f4d88c65bd1411a7fb69358788f11f967fe"
    },
    "prior_adopter_result": {
      "git_blob": "c2552bd04038dd861ebe454fb96ee0fd69cb349f",
      "bytes": 2866949,
      "sha256": "f79c68327d4d9d7fbad23a06ff83d3a528c3a62bd9b23a1446c5497048be8fd8"
    },
    "prior_adopter_entry": {
      "git_blob": "f37f506a827841a6b0335103b99de96d57e6274d",
      "bytes": 2005,
      "sha256": "23d6d08f0ed888beb8ac9e0810aab6e6dbf097ac3e515cbfc07bfe0312625f86"
    },
    "prior_adopter_receipt": {
      "git_blob": "acd2fba177116f5b7ca0e4014b11eab0dddb6d44",
      "bytes": 2568,
      "sha256": "51874fde21d5f0182ad6ed333888c3f5b531f0c6168cafd84368ca1a84735bee"
    },
    "prior_adopter_peer": {
      "git_blob": "cd67230b1e2c79dae47d0d8534fbfa64d0c09c3c",
      "bytes": 3038,
      "sha256": "18d3bd09eb62a4d4e8f94201dc3d81a3aa45362db0492e45ddaaff009f908c91"
    },
    "prior_adopter_postcheck": {
      "git_blob": "fb8e8293da81a96296bfdab56cd2fea8f67e1896",
      "bytes": 3070,
      "sha256": "5f14994743028d378e37148b48aaf867df3924bdf951f95c9ce5611884b5af35"
    },
    "historical_native40_input_map": {
      "git_blob": "493beb595961ccc7f0d65e108588a6d4544889f1",
      "bytes": 31543,
      "sha256": "f08c575b16b8deaf1dfa32523c24892615b4a8d31bb65d04c2ca6bcfc5a624d6"
    },
    "plan": {
      "git_blob": "b46b0107b7f1b1bc5f7c23512080dda600d17fd0",
      "bytes": 1124597,
      "sha256": "49ce8f7e75c4bb055b0fe759f3564177018911de87aff7387adf33e8e4746332"
    },
    "observation": {
      "git_blob": "a2b437bff702fae39230f190e12f436d0a321880",
      "bytes": 91368,
      "sha256": "507376dd8b20c296eed68ac40f3c5aca3358770dcab4c8fa7af8007df33ee8ff"
    },
    "observer_input": {
      "git_blob": "50cf3ae75fe56c2b01c94bc6a3efbcbf99185e29",
      "bytes": 41468,
      "sha256": "52459c29ef050ab006850b88912fe8febf686f226fa4575fb7bfae1310623f0c"
    },
    "observer_peer": {
      "git_blob": "9a25c9454564a2facbf287046191b7395bd74281",
      "bytes": 2079,
      "sha256": "fe911909a4020ab82e8a3f6032cda16590490d14d6d29fd639803d17827c5dd9"
    },
    "observer_entry": {
      "git_blob": "0897ff55220517a4d35a484bd76daa4edbfe4aa0",
      "bytes": 1393,
      "sha256": "ac44dfe783171eaaabdeba51d638df92f434bbb3613e3cce5697fad030050a91"
    },
    "observer_receipt": {
      "git_blob": "8788511457ec697f051f306cd52a83c89b55f94e",
      "bytes": 1174,
      "sha256": "7bf3a59a354b94b0b75a6c5dd92280024e20b676db5f19419100cf5b7ac9fb4a"
    },
    "member_readback": {
      "git_blob": "dedd4500ab0435a352ba912438798415c40a6647",
      "bytes": 26125,
      "sha256": "73c37850b7d87e9272cabf3d19bccc4c37e56da58662644797b82c31898add01"
    },
    "physical_stage_readback": {
      "git_blob": "96ca1e51e52157739b39f91d66004739e41220c2",
      "bytes": 16979,
      "sha256": "92ceb2b3902222a2f6c4043ba00ffdfb2d970e34532ca85be92c10f99b007417"
    },
    "raw_tree_metadata": {
      "git_blob": "3b4850856653336ddd93e479f8fdaa240321e2fe",
      "bytes": 17890,
      "sha256": "9a8880c01d7e476cbafa47b37db92387e2f6ef270dc9ab7e9b7062bf438bff7a"
    },
    "original_log_entry": {
      "git_blob": "78d9f2f33587f641d64012b1e17f43465f650f8b",
      "bytes": 324,
      "sha256": "8130f5974c2550dabd80827d64019db02bab9be5322b2b9187334a33c13b9821"
    },
    "current_publisher_source": {
      "git_blob": "535edc6f36a5a3df48eebe8b0b21fc380c86b201",
      "bytes": 5163,
      "sha256": "23c3261fce3cdf57af465f21d94039307afda6e223412d04d2d68f04103ee4b7"
    },
    "current_publication_entry": {
      "git_blob": "709d27b650a70b172b395fbd52c32a224930f7c3",
      "bytes": 2028,
      "sha256": "e22281a470337a2362a5d9d5007e33376773457ed948c329865b8f259da7fd60"
    },
    "current_publication_result": {
      "git_blob": "0edbd8f06b5af5537218d1be1c9e15400427c17f",
      "bytes": 349,
      "sha256": "dccbb52a7ad8874957991e14efbfa30bde818e3420c3ab379c66b5f1b5f887c6"
    },
    "current_initial_stage_readback": {
      "git_blob": "09d665082a4f547f556ff5cbb4a7d2b45a393de5",
      "bytes": 7627,
      "sha256": "d2dd20fd4bff3f6f8313ee9f1683b2ac19ed3b89fde610365912ec899be8ec98"
    },
    "current_release": {
      "git_blob": "295306239d892e9e96dbd863cc5e0fb760f309f5",
      "bytes": 2098,
      "sha256": "f3dd0af1cb1f50cd82b2eb63d40f9b885c7976a540a4cbfa98e6ebc448cacb7e"
    },
    "current_control_peer": {
      "git_blob": "881061f6c5b2b1c4d4b775c9f781babd0e13487d",
      "bytes": 3314,
      "sha256": "9c34b9467341bb82015c10a09a11ed1a589d1aafcc1ea34f1bc9cd06b48eae7c"
    },
    "current_manifest": {
      "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
      "bytes": 235460,
      "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
    },
    "complete_validation_receipt": {
      "git_blob": "3046b2b98bbb5ecb1573d93cc4bc36d2924e1780",
      "bytes": 3953,
      "sha256": "1eafc3d0a46916ac106b6bd141162882c6b62637e044ac0a8113037643544bc2"
    },
    "complete_validation_result": {
      "git_blob": "3d80c61a0837eecdddd68a95c0a125e0f58a5135",
      "bytes": 738837,
      "sha256": "f59a37e3b348f3d46511c8cb49173911a9f833ade7ab098942d1e6beea80b529"
    },
    "companion_stage_readback": {
      "git_blob": "9d1575dc79e6ae75911093d4f9f9fc297dfc892a",
      "bytes": 43852,
      "sha256": "4003effc61f1ec0b18042d86c0424078180ffe2b34813880c4d5c937f0cea4d1"
    },
    "transport_receipt": {
      "git_blob": "e6892124ec435546bac0a635fc1fa57d6f876bfd",
      "bytes": 5240,
      "sha256": "690a5763f159c2a528a9bf01dfe3c5e5f62eb34c99d2fe3a25fb779f8a41c0bb"
    },
    "transport_result": {
      "git_blob": "c5c17062af689169a26cf351a47ec4134d899392",
      "bytes": 21934,
      "sha256": "8dddd804d9b06330b30d4f7077f941abcfa43cafd871071585ec80adf8275798"
    },
    "native41_zero_custody": {
      "git_blob": "e3d08168b9655bb25213c8574e422f28e641f65f",
      "bytes": 7270,
      "sha256": "c78ba2303fb8a8ea9116990677809c97fd3994e844fa47466be97e813027f6ab"
    }
  },
  "execution_by_author": {
    "adopter": 0,
    "retained_validator": 0,
    "observer": 0,
    "native": 0,
    "provider": 0,
    "source": 0,
    "driver": 0,
    "original_endpoints": 0,
    "refs": 0
  }
};
function validateFinite196Native42Adoption(input){
  const B=NATIVE42_ADOPTION_BINDINGS;
  const audit=[];
  const require=(ok,label)=>{audit.push({name:label,pass:!!ok});if(!ok)throw Error("Native42 adoption input: "+label);};
  const exact=(a,b,label)=>require(equal(a,b),label);
  const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
  const copy=v=>JSON.parse(JSON.stringify(v));
  const read=(w,label,pin)=>{
    require(w&&typeof w.raw==="string"&&pinOK(w.pin),label+" complete wrapper");
    exact(textPin(w.raw),w.pin,label+" complete byte identity");
    if(pin)exact(w.pin,pin,label+" exact immutable authority");
    return JSON.parse(w.raw);
  };
  exact(input.schema,"P196_FINITE196_NATIVE42_ADOPTION_BUILDER_INPUT_V1","exact current input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete current document map");
  exact(Object.keys(D).sort(),Object.keys(B.document_pins).sort(),"all exact current input roles");
  const values={};
  for(const [key,pin] of Object.entries(B.document_pins)){
    if(key==="current_publisher_source"){
      require(D[key]&&typeof D[key].raw==="string"&&pinOK(D[key].pin),"complete publisher source");
      exact(textPin(D[key].raw),pin,"whole publisher identity");exact(D[key].pin,pin,"publisher wrapper identity");
    }else values[key]=read(D[key],key,pin);
  }
  for(const [key,record] of Object.entries(B.records))exact(values[key],record,"entire exact current metadata record "+key);
  const retainedMap=values.historical_native40_input_map;
  exact([retainedMap.schema,retainedMap.input_schema,retainedMap.source,retainedMap.bindings],
    ["P196_NATIVE40_ADOPTER_INPUT_MAP_V1","P196_FINITE196_NATIVE40_ADOPTION_BUILDER_INPUT_V1",B.historical_native40_source,B.historical_native40_bindings],
    "retained Native40 exact validation interface");
  const retainedInput=input.retained_native40;
  require(retainedInput&&typeof retainedInput==="object","complete retained Native40 immutable-map hydration");
  exact(retainedInput.schema,retainedMap.input_schema,"retained Native40 input schema");
  exact(Object.keys(retainedInput.documents).sort(),Object.keys(retainedMap.documents).sort(),"all exact retained Native40 document roles");
  for(const[key,pin]of Object.entries(retainedMap.documents))exact(retainedInput.documents[key].pin,pin,"retained Native40 exact role "+key);
  const previous=retainedInput.retained_native39,previousMap=retainedMap.retained_native39;
  exact(previous.schema,previousMap.schema,"retained Native39 input schema");
  exact(Object.keys(previous.documents).sort(),Object.keys(previousMap.documents).sort(),"all retained Native39 roles");
  for(const[key,pin]of Object.entries(previousMap.documents))exact(previous.documents[key].pin,pin,"retained Native39 identity "+key);
  exact(previous.retained_native38.schema,previousMap.retained_native38.schema,"retained Native38 input schema");
  for(const group of ["documents","retained_native37_documents"]){
    exact(Object.keys(previous.retained_native38[group]).sort(),Object.keys(previousMap.retained_native38[group]).sort(),"all exact retained historical group "+group);
    for(const[key,pin]of Object.entries(previousMap.retained_native38[group]))exact(previous.retained_native38[group][key].pin,pin,"retained complete historical identity "+group+"."+key);
  }
  const retained=validateFinite196Native40Adoption(retainedInput);
  exact(retained.status,"EXACT_ACTUAL_OBSERVATION_AND_LITERAL208_PREFIX_VALIDATED","all literal Native40 and older source/type/partial validation gates");
  const plan=values.plan,prior=values.prior_providers,ledger=values.prior_consumption,priorAdoption=values.prior_adoption,ratification40=values.prior_ratification;
  const union=prior;
  const priorEntry=values.prior_adopter_entry,priorReceipt=values.prior_adopter_receipt,priorResult=values.prior_adopter_result,priorPeer=values.prior_adopter_peer,priorPostcheck=values.prior_adopter_postcheck;
  const obs=values.observation,observedInput=values.observer_input,rawReadback=values.member_readback,physicalReadback=values.physical_stage_readback,companionReadback=values.companion_stage_readback;
  exact([prior.schema,prior.status],["P196_ACTUAL211_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE40_PARTITION_ADOPTED"],"actual211 authority schema");
  exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[211,211,120604416],"exact current211 counts and whole bytes");
  exact(prior.providers,retained.prospectiveProviders,"all211 provider rows satisfy complete retained validation");
  exact(prior.providers.slice(0,208),retained.union.providers,"entire first208 retained qualification rows literal");
  exact(prior.providers.slice(0,208),retained.prior.providers,"original208 Native40 execution scope literal");
  exact([prior.adoption,prior.current1158],[D.prior_adoption.pin,D.prior_consumption.pin],"actual211 adoption/current identities");
  exact([priorAdoption.schema,priorAdoption.status],["P196_FINITE196_NATIVE40_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE40_PARTITION"],"exact prior complete Native40 adoption");
  exact(priorAdoption.source_and_type_admissions,retained.admissions,"only three exact actual40 source/type admissions");
  exact([priorAdoption.consumed,priorAdoption.rejected_sources,priorAdoption.uninvoked,priorAdoption.unresolved_sources,priorAdoption.no_source_entry,priorAdoption.held_source_objects],
    [retained.consumed,retained.rejected,retained.uninvoked,retained.unresolved,retained.notEntered,retained.heldSourceObjects],"whole prior Native40 mixed partition retained");
  exact(ledger.excluded_source_ids,retained.ids,"all prior1158 exact consumed identities");
  exact([ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1158,1158,1158],"unique complete current1158");
  exact(prior.binary_full_readback,{prior208:retained.union.binary_full_readback,native40:retainedInput.documents.member_readback.pin},"literal outer prior208/native40 existing binary custody");
  exact(ratification40.actual_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin},"actual211 ratified whole output identities");
  exact([ratification40.schema,ratification40.status,ratification40.providers,ratification40.current_source_exclusions,ratification40.total_object_bytes],
    ["P196_ROOT_ACTUAL211_AUTHORITY_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL40_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL208",211,1158,120604416],"exact fresh actual211 Root ratification layout");
  exact([ratification40.actual_adopter_entry,ratification40.actual_adopter_result,ratification40.actual_adopter_receipt,ratification40.postcheck],
    [D.prior_adopter_entry.pin,D.prior_adopter_result.pin,D.prior_adopter_receipt.pin,D.prior_adopter_postcheck.pin],"exact actual40 data-adopter evidence chain");
  exact([ratification40.new_admissions,ratification40.new_consumptions,ratification40.first208_complete_rows_literal,ratification40.failed_sources_not_admitted,ratification40.all_original_execution_provenance_retained,ratification40.no_original_endpoint_or_compiler_replay],
    [3,6,true,true,true,true],"actual40 exact complete qualification and no replay");
  exact([ratification40.original196,ratification40.unrestricted_original_all_N_DFA],["OPEN","OPEN"],"no global mathematical promotion");
  exact([priorEntry.source,priorEntry.bindings,priorEntry.input_map,priorEntry.root_peer],
    [B.historical_native40_source,B.historical_native40_bindings,D.historical_native40_input_map.pin,D.prior_adopter_peer.pin],"prior actual entry exact reviewed helper and hydration map");
  exact([priorEntry.invocation_number,priorEntry.automatic_retry_allowed,priorEntry.source_or_type_compilation,priorEntry.original_endpoint_requests],[1,false,0,0],"one actual prior pure-data call and no compilation");
  exact([priorReceipt.schema,priorReceipt.status],["P196_ROOT_NATIVE40_DATA_ADOPTER_RECEIPT_V1","ACTUAL_DATA_ADOPTER_COMPLETED_ONCE_DOCUMENTS_VERIFIED"],"prior actual receipt complete status");
  exact([priorReceipt.source,priorReceipt.input_map,priorReceipt.entry,priorReceipt.result,priorReceipt.root_peer,priorReceipt.postcheck],
    [B.historical_native40_source,D.historical_native40_input_map.pin,D.prior_adopter_entry.pin,D.prior_adopter_result.pin,D.prior_adopter_peer.pin,D.prior_adopter_postcheck.pin],"prior actual receipt complete immutable chain");
  exact(priorReceipt.documents,{adoption:D.prior_adoption.pin,current:D.prior_consumption.pin,providers:D.prior_providers.pin},"prior actual receipt exact output roles");
  exact([priorReceipt.actual_data_adopter_invocations,priorReceipt.observer_native_source_type_original_endpoint_replays,priorReceipt.automatic_retry_allowed],[1,0,false],"prior actual data invocation accounting");
  exact([priorResult.schema,priorResult.status,priorResult.complete_batch],["P196_FINITE196_NATIVE40_ADOPTION_BUILDER_RESULT_V1","DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",true],"prior completed data result");
  exact(priorResult.execution,{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},"prior data builder performs no runtime or publication actions");
  exact(priorResult.counts,priorReceipt.counts,"prior result and receipt exact whole dimensions");
  for(const[name,role,value]of [["providers","prior_providers",prior],["current","prior_consumption",ledger],["adoption","prior_adoption",priorAdoption]]){
    exact(read(priorResult.documents[name],"prior actual result complete "+name,D[role].pin),value,"prior actual output whole record "+name);
    exact(priorResult.documents[name].raw,D[role].raw,"prior actual output full serialization "+name);
  }
  exact([priorPeer.source,priorPeer.bindings,priorPeer.input_map],[B.historical_native40_source,B.historical_native40_bindings,D.historical_native40_input_map.pin],"prior full distinct reviewed flat subject");
  exact(priorPeer.findings,[],"prior distinct review no findings");
  exact([priorPostcheck.schema,priorPostcheck.actual_result,priorPostcheck.comparisons,priorPostcheck.findings,priorPostcheck.source_compiler_invocations,priorPostcheck.original_endpoint_requests],["P196_ROOT_NATIVE40_DATA_ADOPTER_POSTCHECK_V1",D.prior_adopter_result.pin,29,[],0,0],"actual prior postcheck exact result and scope");
  require(priorPostcheck.checks.length===29&&priorPostcheck.checks.every(r=>r.pass===true),"all29 independent prior postchecks passed");
  exact(ratification40.uninvoked_Minimal_not_consumed,true,"prior Minimal remains explicitly unconsumed");
  exact([plan.baseline.actual211,plan.baseline.current1158,plan.baseline.native40_adoption,plan.baseline.native40_ratification],
    [D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin,D.prior_ratification.pin],"frozen42 control exact211/current1158 authority");
  exact(plan.prior_actual_authority.native40_actual_authority,{...ratification40.actual_authority,ratification:D.prior_ratification.pin},"observer plan exact prior actual authority");
  exact(plan.prior_actual_authority.native40_ratification,ratification40,"whole fresh compact prior ratification");
  exact(plan.prior_actual_authority.native40_original_execution_authority,priorAdoption.original_execution_authority,"original208 execution retained separately");
  exact(plan.prior_actual_authority.native39_concurrent_held_union,priorAdoption.prior_native39_concurrent_held_qualification_union,"historical205 held union retained separately from original203 execution");
  exact(plan.prior_actual_authority.source_and_type_admissions,priorAdoption.source_and_type_admissions,"whole prior admitted source/type rows");
  exact(plan.expected_restore.providers.length,211,"original42 restores all211 admitted objects");
  exact(plan.counts,B.expected_counts,"frozen six-source counts");
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy211 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"actual42 original211 execution origin");
  exact(plan.concurrent_held_union_policy.original_provider_table,D.prior_providers.pin,"observer original211 authority is immutable");
  exact([plan.concurrent_held_union_policy.observer_rebase_allowed,plan.concurrent_held_union_policy.later_data_union_requires_exact_ratified_authority],[false,true],"explicit concurrent held-union boundary");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact actual observer input");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){native[name]=read(observedInput.documents[name],"actual original "+name);refs[name]=observedInput.documents[name].pin;}
  exact(Object.keys(observedInput.documents).sort(),["activation","custody","inventory","jobs","result","run"],"all six original document roles");
  exact(obs.schema,"P196_FINITE196_NATIVE42_OBSERVATION_V1","current observation schema");
  require(["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","VERIFIED_INCOMPLETE_NATIVE_OUTPUT","VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"].includes(obs.status),"verified actual observation status");
  exact(obs.findings,[],"no actual observation findings");
  require(Array.isArray(obs.checks)&&obs.checks.length>0&&obs.checks.every(r=>r.pass===true)&&obs.comparisons===obs.checks.length,"all actual observer predicates pass");
  exact(obs.plan,B.plan,"actual observer exact plan");
  exact(obs.documents,refs,"all six original observer document pins");
  exact([obs.run_id,obs.job_id,obs.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"observation exact actual origin");
  exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"actual observer no replay");
  exact([native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"],"sole terminal original run");
  require(Array.isArray(native.jobs.jobs)&&native.jobs.jobs.length===1,"one original native job");
  exact([native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"],"sole terminal original job identity");
  exact(native.activation,plan.original_activation,"entire original published activation");
  exact(refs.activation,plan.frozen.activation,"original activation byte identity");
  const inv=native.inventory,custody=native.custody;
  exact([native.result.schema,native.result.run_id,native.result.head],["P196_FINITE196_NATIVE42_RESULT_V1",B.origin.run_id,B.origin.head],"actual original result origin");
  exact(native.result.inventory,refs.inventory,"original result inventory identity");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE42_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"exact whole current inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"complete original member inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"actual observer read every original member");
  exact(refs.custody,B.actual_evidence.custody,"exact raw Root custody identity");
  exact(custody,B.current_custody_record,"whole actual Root custody record retained");
  exact([custody.schema,custody.status],["P196_ROOT_NATIVE42_ORIGINAL_CUSTODY_V1","COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING"],"actual immutable pre-observation custody schema");
  exact(custody.origin,B.origin,"current custody full original origin");
  for(const key of ["run","jobs","result","inventory"])exact(custody[key],refs[key],"direct current custody pin "+key);
  exact([custody.activation_published,custody.activation_values_equal],[refs.activation,true],"distinct activation serialization preserves whole values");
  exact(custody.activation_saved,inv.files.find(r=>r.path==="ACTIVATE.json").pin,"actual saved activation member identity");
  require(!equal(custody.activation_saved,refs.activation),"distinct published and native serialization pins retained");
  exact([custody.member_readback,custody.physical_readback],[D.member_readback.pin,D.physical_stage_readback.pin],"current custody physical whole-read chain");
  exact(custody.physical_checkpoint,{commit:B.actual_physical_checkpoint.commit,tree:B.actual_physical_checkpoint.tree,parent:B.actual_physical_checkpoint.parent,prefix:plan.checkpoint_root+"/original"},"current custody exact nested checkpoint");
  exact([custody.raw_tree,custody.current_members,custody.current_bytes,custody.findings],[inv.raw_tree,inv.file_count,inv.total_bytes,[]],"complete current custody cardinality");
  exact([custody.source_compiler_invocations,custody.imported_type_compiler_invocations,custody.prior_provider_compiler_invocations],[5,3,0],"exact original source/type entries and no accepted-source recompile");
  exact([custody.source_and_full_type_passes,custody.public_types_passed,custody.rejected_source_count,custody.uninvoked_source_count,custody.admissions_claimed],[3,9,2,1,0],"immutable pre-adoption custody partition");
  exact(custody.current_authority,{...ratification40.actual_authority,ratification:D.prior_ratification.pin,providers_count:211,current_source_exclusions:1158,total_object_bytes:120604416,status:"ACTUAL_ROOT_RATIFIED"},"custody retains complete actual211 authority");
  exact([rawReadback.schema,rawReadback.status],["P196_NATIVE42_WHOLE_ORIGINAL_MEMBER_READBACK_V1","ALL65_WHOLE_BODIES_MATCH"],"actual complete member readback schema");
  exact([rawReadback.origin,rawReadback.inventory],[{run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head},refs.inventory],"whole member readback exact original origin");
  exact([rawReadback.physical_checkpoint,rawReadback.physical_prefix],[B.actual_evidence.physical_commit,plan.checkpoint_root+"/original"],"whole member exact physical origin");
  exact([rawReadback.files,rawReadback.unique_blobs,rawReadback.total_bytes,rawReadback.UTF8_files,rawReadback.UTF8_unique_blobs,rawReadback.binary_files,rawReadback.binary_bytes,rawReadback.original_log_requests,rawReadback.findings],[inv.file_count,inv.unique_blob_count,inv.total_bytes,59,52,6,3147544,1,[]],"complete65/59text/6binary cardinality");
  require(Array.isArray(rawReadback.rows)&&rawReadback.rows.length===inv.file_count,"all whole original rows represented");
  for(const row of rawReadback.rows){
    const binary=row.path.endsWith(".olean");
    exact([row.whole_read,row.commit,row.kind,row.encoding],[true,B.actual_evidence.physical_commit,binary?"binary":"UTF8",binary?"strict_base64":"UTF8"],"whole original body and strict binary decode "+row.path);
    exact(row.pin,inv.files.find(r=>r.path===row.path)?.pin,"whole read exact original inventory identity "+row.path);
  }
  const binaryRows=rawReadback.rows.filter(r=>r.path.endsWith(".olean"));
  exact([binaryRows.length,binaryRows.reduce((n,r)=>n+r.pin.bytes,0)],[6,3147544],"all six whole original binary objects");
  const rb={...rawReadback,members:rawReadback.rows.map(r=>({path:r.path,pin:r.pin,matched:r.whole_read===true}))};
  const physicalPaths=new Map(),companionPaths=new Map();
  for(const [record,bound,paths,label] of [[physicalReadback,B.actual_physical_checkpoint,physicalPaths,"original"],[companionReadback,B.actual_companion_checkpoint,companionPaths,"companion"]]){
    exact([record.schema,record.status,record.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"complete "+label+" placement");
    exact([record.commit,record.tree,record.parent,record.paths],[bound.commit,bound.tree,bound.parent,bound.paths],"exact "+label+" checkpoint tuple");
    require(Array.isArray(record.checks)&&record.checks.length===record.paths,"all "+label+" placement rows");
    for(const row of record.checks){require(typeof row.path==="string"&&!paths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched "+label+" path");paths.set(row.path,row.sha);}
  }
  const rawPrefix=plan.checkpoint_root+"/original/",metadataPrefix=plan.checkpoint_root+"/";
  exact([rawPrefix,metadataPrefix],[B.actual_member_prefix,B.actual_metadata_prefix],"exact original path prefixes");
  for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"exact original physical member "+row.path);
  const rawTree=values.raw_tree_metadata;
  exact([rawTree.sha,rawTree.truncated],[inv.raw_tree,false],"whole original raw tree metadata");
  exact(rawTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0])),inv.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole original tree exactly equals inventory");
  const originalCompanions={
    [rawPrefix+"RUN.json"]:refs.run,[rawPrefix+"JOBS.json"]:refs.jobs,
    [rawPrefix+"RESULT.json"]:refs.result,[rawPrefix+"INVENTORY.json"]:refs.inventory,
    [rawPrefix+"ORIGINAL_LOG.txt"]:custody.original_log,[rawPrefix+"ORIGINAL_LOG_ENTRY.json"]:D.original_log_entry.pin,
    [rawPrefix+"PUBLISHER_ENTRY.json"]:D.current_publication_entry.pin,[rawPrefix+"PUBLISHER_RESULT.json"]:D.current_publication_result.pin
  };
  exact([...physicalPaths.keys()].filter(path=>path.startsWith(rawPrefix)).sort(),[...inv.files.map(r=>rawPrefix+r.path),...Object.keys(originalCompanions)].sort(),"exact65 original members plus eight original companion files");
  for(const [path,pin] of Object.entries(originalCompanions)){require(pinOK(pin),"whole original companion pin "+path);exact(physicalPaths.get(path),pin.git_blob,"exact original physical companion "+path);}
  const companionRoles={custody:refs.custody,member_readback:D.member_readback.pin,observer_peer:B.observer_peer,observer_entry:D.observer_entry.pin,observation:D.observation.pin,observer_receipt:D.observer_receipt.pin,observer_source:B.observer,plan:B.plan,observer_interface:B.observer_interface,observer_input:D.observer_input.pin,raw_tree_metadata:D.raw_tree_metadata.pin};
  exact(Object.keys(B.companion_role_paths).sort(),Object.keys(companionRoles).sort(),"all exact current observer companion roles");
  for(const[role,pin]of Object.entries(companionRoles)){
    const path=B.companion_role_paths[role];require(typeof path==="string"&&path.startsWith(metadataPrefix),"exact current companion prefix "+role);
    exact(companionPaths.get(path),pin.git_blob,"exact physical observer companion "+role);
  }
  const logEntry=values.original_log_entry;
  exact([logEntry.schema,logEntry.status,logEntry.run_id,logEntry.job_id,logEntry.head,logEntry.stage,logEntry.prior_requests,logEntry.repeat_allowed],["P196_NATIVE42_ORIGINAL_LOG_ENTRY_V1","TERMINAL_ORIGINAL_LOG_ACQUISITION_AUTHORIZED",B.origin.run_id,B.origin.job_id,B.origin.head,B.origin.stage,0,false],"exact sole original log entry");
  exact([custody.log_entry,custody.original_log,custody.original_log_requests],[D.original_log_entry.pin,B.actual_evidence.original_log,1],"original log whole pin and single-request custody");
  const observerReceipt=values.observer_receipt,observerEntry=values.observer_entry,observerPeer=values.observer_peer;
  exact([observerReceipt.schema,observerReceipt.status,observerReceipt.findings],["P196_ROOT_NATIVE42_OBSERVER_RECEIPT_V1",obs.status,[]],"actual compact observer receipt");
  exact([observerReceipt.entry,observerReceipt.result,observerReceipt.source,observerReceipt.plan,observerReceipt.input],[D.observer_entry.pin,D.observation.pin,B.observer,B.plan,D.observer_input.pin],"actual observer exact entry/source/input/result");
  exact([observerReceipt.actual_observer_invocations,observerReceipt.readMember_calls,observerReceipt.original_endpoint_requests,observerReceipt.source_compiler_invocations],[1,inv.file_count,0,0],"one actual complete current-byte observer and no replay");
  exact([observerEntry.schema,observerEntry.status],["P196_ROOT_NATIVE42_OBSERVER_ENTRY_V1","SOLE_ACTUAL_OBSERVER_ENTRY_AUTHORIZED"],"exact sole actual observer entry");
  exact([observerEntry.source,observerEntry.plan,observerEntry.input,observerEntry.peer,observerEntry.custody,observerEntry.origin],[B.observer,B.plan,D.observer_input.pin,B.observer_peer,refs.custody,{run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head}],"actual observer entry exact subject/custody/origin");
  exact([observerEntry.member_count,observerEntry.member_bytes,observerEntry.prior_observer_entries,observerEntry.automatic_reentry_allowed,observerEntry.source_compiler_invocations,observerEntry.original_endpoint_requests],[inv.file_count,inv.total_bytes,0,false,0,0],"actual entry whole member counts and isolated boundary");
  exact([observerPeer.schema,observerPeer.status,observerPeer.findings],["P196_ROOT_NATIVE42_BOUND_OBSERVER_PEER_V1","CLOSED_EXACT_ACTUAL_ORIGIN_READY_FOR_SOLE_OBSERVER_ENTRY",[]],"distinct bound observer review closed");
  exact([observerPeer.source,observerPeer.plan,observerPeer.input],[B.observer,B.plan,D.observer_input.pin],"current exact flat observer review subject");
  exact([observerPeer.whole_inverse,observerPeer.checker,observerPeer.input_map,observerPeer.author_checks,observerPeer.comparisons,observerPeer.Root_result_equal_author],[B.observer_static_review.inverse,B.observer_static_review.checker,B.observer_static_review.input_map,B.observer_static_review.checks,813,true],"complete exact reproduced current observer review");
  exact([observerPeer.original_custody,observerPeer.physical_checkpoint,observerPeer.actual_observer_invocations,observerPeer.actual_adopter_invocations],[refs.custody,B.actual_evidence.physical_commit,0,0],"immutable reviewer pre-entry state retained");
  exact([obs.comparisons,obs.complete_batch,obs.all_current_members_read,obs.current_member_count,obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],[846,true,true,65,3,9,9],"exact actual complete observation dimensions");

  exact(plan.current_publication_history,B.current_native42_publication_history,"whole actual42 publication history");
  exact(plan.complete_validation_preflight,B.actual_complete_validation_preflight,"whole separate complete Python data gate");
  exact(plan.syntax_only_preflight,B.actual_syntax_preflight,"historical syntax-only qualification retained");
  const publicationEntry=values.current_publication_entry,publicationSuccess=values.current_publication_result;
  exact([B.current_native42_publication_history.entry,B.current_native42_publication_history.result,B.current_native42_publication_history.publisher,B.current_native42_publication_history.separate_publisher_receipt],[D.current_publication_entry.pin,D.current_publication_result.pin,B.control_publisher,null],"exact entry and returned result; no separate publisher receipt exists");
  exact([publicationEntry.schema,publicationEntry.status,publicationEntry.publisher,publicationEntry.controller,publicationEntry.manifest,publicationEntry.workflow,publicationEntry.peer,publicationEntry.release],["P196_ROOT_NATIVE42_PUBLISHER_ENTRY_V1","ENTERING_ONCE",B.control_publisher,plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"exact current publisher entry");
  exact([publicationEntry.stage,publicationEntry.stage_readback,publicationEntry.automatic_retry,publicationEntry.entry],[B.current_native42_publication_history.stage,D.current_initial_stage_readback.pin,false,"activateFinite196Native42()"],"publisher exact stage and single call");
  exact(publicationEntry.stage.commit,B.origin.stage,"publisher original parent");
  exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.ref.success,publicationSuccess.checks],[B.origin.stage,B.origin.head,refs.activation,true,6],"original publication six parent checks");
  exact([native.activation.controller,native.activation.manifest,native.activation.workflow,native.activation.peer,native.activation.release],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,plan.frozen.control_peer,plan.frozen.release],"actual activation exact frozen source controls");
  exact([native.activation.source_count,native.activation.full_public_type_count,native.activation.ordered_audit_count,native.activation.prior_provider_compiler_invocations_authorized],[6,19,19,0],"frozen six sources19 types and no provider recompile");
  exact([B.current_native42_publication_history.publisher_invocations,B.current_native42_publication_history.native_activations,B.current_native42_publication_history.automatic_retry],[1,1,false],"whole current publisher/native history");
  const publisherSource=D.current_publisher_source;
  for(const token of ['const checks=reads.map(r=>{if(r.status!=="fulfilled")throw r.reason;return r.value;});','checks:checks.length','return{activation_absent:true};','throw Error("native42 actual-parent mismatch "+name)','force:false','release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"','Object.prototype.hasOwnProperty.call(release,k)'])require(publisherSource.raw.includes(token),"literal reviewed publisher guard "+token);
  const rootRelease=values.current_release,rootPeer=values.current_control_peer,currentManifest=values.current_manifest;
  exact([rootRelease.schema,rootRelease.status],["P196_ROOT_NATIVE42_RELEASE_V1","ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"],"exact current flat release");
  for(const [key,pin] of Object.entries({controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,peer:plan.frozen.control_peer,publisher:B.control_publisher}))exact(rootRelease[key],pin,"literal current flat release "+key);
  exact([rootRelease.counts,rootRelease.source_invocations_authorized,rootRelease.imported_type_checks_authorized,rootRelease.public_types,rootRelease.ordered_axiom_audits,rootRelease.prior_provider_compiler_invocations_authorized,rootRelease.automatic_retry_allowed],[plan.counts,6,6,19,19,0,false],"release fixed six-source scope and no replay");
  exact([rootPeer.schema,rootPeer.status,rootPeer.findings],["P196_ROOT_NATIVE42_COMPLETE_CONTROL_PEER_V1","CLOSED_COMPACT_FINITE196_NATIVE42_CONTROL",[]],"current bounded control peer closed");
  exact([rootPeer.subject.controller,rootPeer.subject.manifest,rootPeer.subject.workflow,rootPeer.subject.publisher],[plan.frozen.controller,plan.frozen.manifest,plan.frozen.workflow,B.control_publisher],"whole current control subject");
  exact([rootPeer.comparisons,rootPeer.exact_author_result,rootPeer.counts,rootPeer.source_or_type_invocations],[143,true,plan.counts,0],"exact reproduced bounded143 control review and retained full controls");
  exact([rootRelease.publisher_entry,rootPeer.publisher_entry],["activateFinite196Native42()","activateFinite196Native42()"],"exact publisher entry interface");
  exact([currentManifest.counts,currentManifest.limits],[plan.counts,plan.limits],"literal frozen counts and limits");
  exact(currentManifest.baseline,plan.baseline,"entire original211 manifest baseline");
  exact(currentManifest.current_consumption,{authority:D.prior_consumption.pin,count:1158,excluded_source_ids:ledger.excluded_source_ids},"unchanged full original1158 source ledger");
  exact(currentManifest.build_order.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),plan.expected_inputs_verified.verified,"all six exact current source/driver/API/peer tuples");
  exact([plan.expected_inputs_verified.manifest,plan.expected_inputs_verified.baseline,plan.expected_inputs_verified.counts,plan.expected_inputs_verified.excluded_source_count],[plan.frozen.manifest,plan.baseline,plan.counts,1158],"exact full original verification output");
  const initialStageReadback=values.current_initial_stage_readback;
  exact([initialStageReadback.schema,initialStageReadback.status,initialStageReadback.commit,initialStageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.origin.stage,0],"actual current control-stage byte custody");
  require(initialStageReadback.checks.length===initialStageReadback.paths&&initialStageReadback.checks.every(r=>r.matched===true),"all current stage placements exact");
  const expectedControlRows=["controller","manifest","workflow","peer","release"].map(name=>({name,path:name==="workflow"?plan.workflow_path:plan.checkpoint_root+"/"+({controller:"CONTROLLER.py",manifest:"MANIFEST.json",peer:"PEER.json",release:"ROOT_RELEASE.json"}[name]),pin:plan.frozen[name==="peer"?"control_peer":name]}));
  for(const row of expectedControlRows)require(initialStageReadback.checks.some(x=>x.path===row.path&&x.sha===row.pin.git_blob&&x.matched===true),"canonical current staged control "+row.name);
  const gateReceipt=values.complete_validation_receipt,gateResult=values.complete_validation_result;
  exact([gateReceipt.schema,gateReceipt.status,gateReceipt.findings],["P196_ROOT_NATIVE41_COMPLETE_DATA_GATE_RECEIPT_V1","ACTUAL_COMPLETE_PINNED_DATA_VALIDATION_PASS",[]],"retained complete isolated41 data gate");
  exact([gateReceipt.controller,gateReceipt.manifest,gateReceipt.result],[B.actual_complete_validation_preflight.exact_validated_controller,plan.frozen.manifest,D.complete_validation_result.pin],"retained gate exact controller/manifest/result roles");
  exact([rootRelease.retained_actual_data_gate,rootPeer.retained_complete_actual_data_gate],[D.complete_validation_receipt.pin,D.complete_validation_receipt.pin],"current controls retain exact complete predicate gate");
  exact([gateResult.schema,gateResult.status,gateResult.input,gateResult.documents_whole_read,gateResult.document_bytes,gateResult.findings],["P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_RESULT_V1","PASS_COMPLETE_PINNED_VALIDATION",B.actual_complete_validation_preflight.input,400,54142539,[]],"actual gate all400 whole documents");
  require(Array.isArray(gateResult.cases)&&gateResult.cases.length===1,"exact sole retained validation case");
  const gateCase=gateResult.cases[0];
  exact([gateCase.name,gateCase.controller,gateCase.manifest,gateCase.actual_outcome,gateCase.matches_expected,gateCase.exception,gateCase.require_evaluations,gateCase.validate_inputs_distinct_require_sites,gateCase.validate_inputs_predicate_sites.length,gateCase.validate_inputs_unvisited_require_sites,gateCase.require_failures,gateCase.api_adapter_attempts],["fresh_native41_full_validation",gateReceipt.controller,plan.frozen.manifest,"RETURNED",true,null,4381,1307,1307,[],[],[]],"all retained complete Python predicate sites reached successfully");
  exact(gateCase.inputs_verified,plan.expected_inputs_verified,"full actual original verification output equals literal frozen plan");
  exact([gateReceipt.require_evaluations,gateReceipt.require_sites,gateReceipt.visited_require_sites,gateReceipt.whole_documents,gateReceipt.document_bytes],[4381,1307,1307,400,54142539],"actual retained complete predicate counters");
  require(gateReceipt.checks.every(r=>r.pass===true),"retained Root gate checks all pass");
  exact([gateResult.execution.data_only_checker_invocations,gateResult.execution.extracted_validate_inputs_invocations],[1,1],"single isolated retained gate execution");
  for(const key of ["whole_controller_module_execution","controller_main_invocations","runtime_installs","provider_restores","source_compiler_invocations","imported_type_compiler_invocations","original_endpoint_requests","observer_invocations","adopter_invocations","publisher_invocations"])exact(gateResult.execution[key],0,"complete data gate no "+key);
  exact(gateReceipt.execution,gateResult.execution,"complete gate execution scope retained literally");
  const transportReceipt=values.transport_receipt,transport=values.transport_result,zero41=values.native41_zero_custody;
  exact([plan.transport_preflight,plan.native41_zero_entry_history,plan.frozen_manifest_identity],[B.actual_transport_preflight,B.native41_zero_entry_history,B.frozen_manifest_identity],"separate current transport, zero-entry41 and frozen proof identity");
  exact([transportReceipt.schema,transportReceipt.status,transportReceipt.result,transportReceipt.retained_data_gate,transportReceipt.findings],["P196_ROOT_NATIVE42_TRANSPORT_RECEIPT_V1","ACTUAL_EXACT_TRANSPORT_PASS",D.transport_result.pin,D.complete_validation_receipt.pin,[]],"actual exact transport Root receipt");
  exact([transportReceipt.checker,transportReceipt.input,transportReceipt.envelope,transportReceipt.actual_comparisons],[B.actual_transport_preflight.checker,B.actual_transport_preflight.input,B.actual_transport_preflight.envelope,203],"actual transport full evidence chain");
  exact([rootRelease.actual_transport,rootPeer.actual_transport,publicationEntry.transport],[D.transport_receipt.pin,D.transport_receipt.pin,D.transport_receipt.pin],"actual transport bound to publisher and review");
  exact([rootRelease.original41_noentry,rootPeer.original41_noentry,publicationEntry.original41_noentry,plan.native41_zero_entry_history.root_closure],[D.native41_zero_custody.pin,D.native41_zero_custody.pin,D.native41_zero_custody.pin,D.native41_zero_custody.pin],"closed original41 history separately bound");
  exact([transport.status,transport.comparisons,transport.findings],[B.actual_transport_preflight.status,203,[]],"actual203 transport predicates pass");
  require(transport.checks.length===203&&transport.checks.every(r=>r.pass===true),"all actual bounded transport checks pass");
  exact(transport.execution,B.actual_transport_preflight.execution,"whole bounded transport execution accounting");
  exact(transportReceipt.execution,transport.execution,"Root actual transport accounting matches result");
  exact([transport.execution.actual_transport_GET_calls,transport.execution.automatic_retries,transport.details.negative_identity_controls],[3,0,11],"bounded three GET and all negative identity controls");
  exact([transport.details.corrected_controller,transport.details.manifest,transport.details.validation_function],[plan.frozen.controller,plan.frozen.manifest,B.actual_complete_validation_preflight.canonical_AST_function],"actual repaired transport and unchanged full validation function");
  exact([transportReceipt.raw_validation_slice,transportReceipt.AST_validation_source],[B.actual_complete_validation_preflight.complete_raw_function,B.actual_complete_validation_preflight.canonical_AST_function],"distinct exact raw and AST trailing-line projections retained");
  exact(transport.details.complete_controller_AST_and_compile_without_execution,true,"actual complete old/current syntax-only verification");
  for(const key of ["controller_module_execution","controller_main","activation_guard","validate_inputs","provider_restore","runtime_install","Lean_source","Lean_type","observer","adopter","git_ref_changes"])exact(transport.execution[key],0,"actual transport no "+key);
  exact([B.actual_complete_validation_preflight.exact_current_controller,B.actual_complete_validation_preflight.exact_current_manifest],[plan.frozen.controller,plan.frozen.manifest],"literal predicates retained in exact current transport successor");
  exact([zero41.schema,zero41.status],["P196_ROOT_NATIVE41_PRE_SOURCE_FAILURE_CUSTODY_V1","CLOSED_ORIGINAL_NO_SOURCE_OR_TYPE_ENTRY"],"original41 closed no-entry history");
  exact(zero41.source_selection.map(({index,module,source,driver,status,source_compiler_invocations,imported_type_compiler_invocations})=>({index,module,source,driver,status,source_compiler_invocations,imported_type_compiler_invocations})),plan.targets.map((t,index)=>({index,module:t.module,source:t.source,driver:t.public_type_audit.source,status:"UNENTERED_BEFORE_VALIDATE_INPUTS",source_compiler_invocations:0,imported_type_compiler_invocations:0})),"all six original41 sources genuinely unentered");
  exact([zero41.original_result,zero41.original_inventory,zero41.original_failure],[B.native41_zero_entry_history.result,B.native41_zero_entry_history.inventory,B.native41_zero_entry_history.failure],"original41 exact failure evidence");
  exact([zero41.unchanged_authority.providers,zero41.unchanged_authority.current],[D.prior_providers.pin,D.prior_consumption.pin],"zero-entry41 leaves authority literal");
  for(const key of ["source_compiler_invocations","imported_type_compiler_invocations","validate_inputs_invocations_in_native_run","provider_restores","runtime_installs","observer_invocations","adopter_invocations"])exact(zero41[key],0,"original41 no "+key);
  exact(B.native41_zero_entry_history.no_native41_adoption_invented,true,"no empty Native41 adoption invented");
  exact([native.result.old_original_endpoint_requests,native.result.git_ref_changes],[0,0],"actual native result no old endpoint/ref action");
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
  if(consumed.length)exact(obs.restored_providers,211,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===211,"preentry restore scope");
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
  const totalProviders=211+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1158+consumed.length,"only actually consumed fresh identities added");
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
  const heldSourceStates=rejected.filter(s=>s.status==="SOURCE_PASS_TYPE_REJECTED"||s.status==="SOURCE_PASS_TYPE_TIMEOUT");
  const heldSourceObjects=heldSourceStates.map(s=>{
    const t=targets[s.index],folder="source_"+s.index,tf=folder+"_public_types";
    require(s.held_object&&pinOK(s.held_object)&&s.held_object.bytes>0,"positive held original source object "+s.index);
    exact(member(folder+"/"+t.module.split(".").at(-1)+".olean"),s.held_object,"whole held object exact original member "+s.index);
    exact(member(folder+"/SOURCE.lean.txt"),t.source,"literal held source "+s.index);
    exact(member(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"literal rejected type driver "+s.index);
    const qualified=read(D["held_qualified_"+s.index],"held non-adoptable original receipt "+s.index,member(folder+"/QUALIFIED_RECEIPT.json"));
    exact([qualified.index,qualified.module,qualified.source,qualified.original.status,qualified.original.candidate_object,qualified.usable_fresh_object],[s.index,t.module,t.source,"PASS",s.held_object,false],"held original source PASS remains outside qualification "+s.index);
    require(["REJECTED","TIMEOUT"].includes(qualified.imported_type_audit.status),"held imported type audit failed "+s.index);
    exact(qualified.status,"IMPORT_TYPE_AUDIT_"+qualified.imported_type_audit.status,"explicit held qualification failure "+s.index);
    exact(qualified.imported_type_audit.source,t.public_type_audit.source,"held type receipt original driver "+s.index);
    exact([qualified.imported_type_audit.original_subject_proof_recompilations,qualified.imported_type_audit.accepted_provider_source_invocations],[0,0],"no replay in held original type audit "+s.index);
    exact(qualified.original.printed_axioms.map(r=>r.declaration),t.audits,"complete held source audit order "+s.index);
    require(qualified.original.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"held source original standard axiom evidence "+s.index);
    require(!admissions.some(a=>a.index===s.index),"held source cannot enter provider list "+s.index);
    return{index:s.index,module:t.module,source:copy(t.source),object:copy(s.held_object),driver:copy(t.public_type_audit.source),required_public_types:t.public_type_audit.public_type_count,ordered_audits:copy(t.audits),source_receipt:member(folder+"/RECEIPT.json"),type_receipt:member(tf+"/RECEIPT.json"),qualified_receipt:member(folder+"/QUALIFIED_RECEIPT.json"),printed_source_axioms:copy(qualified.original.printed_axioms),original_run:copy(B.origin),disposition:copy(s),admitted:false,source_consumed:true,source_replay_authorized:false,qualification:"Original source PASS; imported type driver failure. Held outside provider authority; separate TYPE-ONLY qualification required."};
  });
  const sourceRejectedOnly=rejected.filter(s=>s.status==="SOURCE_REJECTED"||s.status==="SOURCE_TIMEOUT");
  exact({admitted:admissions.length,consumed:consumed.length,rejected:rejected.length,source_rejected:sourceRejectedOnly.length,held_source_objects:heldSourceObjects.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,public_types:admissions.reduce((n,r)=>n+r.public_types,0),ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),new_object_bytes:newBytes},B.actual_summary,"entire measured current observation partition without held-object admission");
  for(const admission of admissions)require(!union.providers.some(row=>row.module===admission.module||equal(row.source,admission.source)),"new current candidate disjoint from all211 qualified rows");
  const retainedHistories=Object.fromEntries(B.preserved_history_keys.map(key=>[key,copy(priorAdoption[key])]));
  exact([prior.providers.length+admissions.length,ledger.count+consumed.length],[totalProviders,ids.length],"derive actual211 successor and exact consumed-marker ledger");
  const prospectiveProviders=[...prior.providers,...admissions];
  exact(prospectiveProviders.slice(0,211),prior.providers,"all first211 complete rows remain literal");
  require(new Set(prospectiveProviders.map(r=>r.module)).size===prospectiveProviders.length,"no current qualified module replacement");
  exact(prospectiveProviders.reduce((n,r)=>n+r.object.bytes,0),120604416+newBytes,"derived prospective total original object bytes");
  return{schema:"P196_NATIVE42_ADOPTION_PREFLIGHT_CONTEXT_V1",status:"EXACT_ACTUAL_OBSERVATION_AND_LITERAL211_PREFIX_VALIDATED",audit,
    values,D,retained,plan,prior,ledger,priorAdoption,ratification40,union,
    obs,native,refs,rb,admissions,consumed,uninvoked,rejected,unresolved,notEntered,states,selectedEvidence,
    heldSourceObjects,sourceRejectedOnly,newBytes,totalProviders,ids,retainedHistories,prospectiveProviders,
    complete_partition:obs.complete_batch,actual_adopter_invocations:0};
}


const NATIVE43_ADOPTION_BINDINGS={
  "schema": "P196_NATIVE43_ADOPTION_BINDINGS_V1",
  "status": "PREPARED_EXACT_ACTUAL_OBSERVER_DATA_ONLY_ADOPTER_UNENTERED",
  "plan": {
    "git_blob": "8091b194b3179bce46056ae2f1535b1df72f8921",
    "bytes": 1244445,
    "sha256": "958b8082ffdbdd5b0fd05e5d537bf624c50f216fdbf45eaea4e9311dd9d1b77f"
  },
  "observer": {
    "git_blob": "a84c80e0389099cfefaef1f4f00f31ade971f453",
    "bytes": 30537,
    "sha256": "e715d99c5b3aa8ef41af1ef94958b101c561a2f0a679e47c2a86307bde5313ad"
  },
  "observer_interface": {
    "git_blob": "1be4d993fc4aae92ab5a395585337a9fa7cdea96",
    "bytes": 14820,
    "sha256": "00ef2fb677cd8e99ea7b80fa0df31022c51bf96dbcb94004e9a61eb3dd04df14"
  },
  "observer_peer": {
    "git_blob": "a57b22282a900c4a3dd082e89fb73ad00c1bf977",
    "bytes": 1342,
    "sha256": "f50a13a1618fef689c555c0c2036f7de4e30deae56a4c92d8e9f7f1129b51a03"
  },
  "original_authority": {
    "providers": {
      "git_blob": "edaa482d5ba39ae82d226cb642a063af894c0633",
      "bytes": 1056947,
      "sha256": "347625a117442e7330607b2df33c4ea22e39e9180a48c7d3858d42209edfc777"
    },
    "current": {
      "git_blob": "99388247734025c8ff469ccea6333b5c40b81fb4",
      "bytes": 59573,
      "sha256": "4cd1a66e4e489d4f0b7ff5c35a5b91d729903fa441c2b1ed184336a976251768"
    },
    "adoption": {
      "git_blob": "06f99307115f6f6e67896cfc9f1b0f10065c856e",
      "bytes": 207311,
      "sha256": "2e4edb04d1bb97f47d76c7e2bdbbe4ddd8f35b7cfbd152b4d8029b15d8973c96"
    },
    "ratification": {
      "git_blob": "bfe4d3040d0a0d3058006cb046be0bfc92ee8c78",
      "bytes": 8269,
      "sha256": "a6c20a1eee21215c2b872355fc11ed945edecd4f3ff10f2447f7e1b73e3b8235"
    }
  },
  "historical_native42_source": {
    "git_blob": "0e0d2e9185d6866a90aa5d9d8be3435b34508a04",
    "bytes": 815765,
    "sha256": "be7d0169caf3b2d93eaab173fd3ee53d0b84a69d751e837ac1ab256e1a0ce316"
  },
  "historical_native42_bindings": {
    "git_blob": "5243ab0faa1b34009a12cf28b4864625b45e9b93",
    "bytes": 88026,
    "sha256": "2226e51c3384efe2aec02fbdae9f3444eebd73ed0dca4281f6698c3b6abf7edb"
  },
  "historical_native42_input_map": {
    "git_blob": "6f9d76484de48694267dc14a272dbfe774ce9408",
    "bytes": 39841,
    "sha256": "6b15ac2b81fe10b62795a2bc691de28dadd1f7fa1b587212e9647f688fd2682c"
  },
  "retained_verifier": {
    "source": {
      "git_blob": "0e0d2e9185d6866a90aa5d9d8be3435b34508a04",
      "bytes": 815765,
      "sha256": "be7d0169caf3b2d93eaab173fd3ee53d0b84a69d751e837ac1ab256e1a0ce316"
    },
    "prefix": {
      "git_blob": "95a679ab1f243292c28242a3de5e190f3e6a2596",
      "bytes": 805070,
      "sha256": "ffc4137ec3f77af985f0d07bad56787b275dd1cfa1ec6a5d2cb8dd41edb47352"
    },
    "removed_builder": {
      "git_blob": "edb2c99eb9c9d89b8d43cd6492459036d43a0d59",
      "bytes": 10695,
      "sha256": "20e4a859cbe1a4d5fbb1b2f10afb8513fbe0adde4121354d1ed86b09990cdcea"
    },
    "preservation": "Complete original verifier prefix, constants and helpers retained literally; old builder export is excluded. New current entry never calls an old builder."
  },
  "original_provider_count": 214,
  "admission_base_provider_count": 214,
  "prior_exclusion_count": 1163,
  "prior_object_bytes": 123699920,
  "expected_counts": {
    "copied_providers": 214,
    "copied_object_bytes": 123699920,
    "new_sources": 9,
    "source_bytes": 98758,
    "drivers": 9,
    "driver_bytes": 20137,
    "public_types": 23,
    "ordered_audits": 23
  },
  "origin": {
    "run_id": 53302757950,
    "job_id": 165072091656,
    "head": "a8194049c0770367327d02ff1a889342be784c0e",
    "stage": "5403fcf3706a0b57c2995f4b9865666f4ef2c50b",
    "attempt": 1,
    "run_number": 1
  },
  "actual_evidence": {
    "schema": "P196_NATIVE43_BOUND_CURRENT_ORIGINAL_EVIDENCE_V1",
    "documents": {
      "run": {
        "git_blob": "0450aa32faa52e7ff6f60b66b51ac44cdbfc6059",
        "bytes": 13887,
        "sha256": "da12dd1a842b81cce593e661909c6167af0ee56dcebfabbea6544cfbe8746ee1"
      },
      "jobs": {
        "git_blob": "3de1e47baa8478e495829f0d87354ea78f54c116",
        "bytes": 2529,
        "sha256": "4ca6804fac5b917739769ac7f5e9ee72ad20bfaca7178e73bd9f37679d1995bb"
      },
      "result": {
        "git_blob": "40452bb98d56bf90f4586b142bca154bb51763c0",
        "bytes": 1112,
        "sha256": "592db3965ef254e5581b25adc427a6145d1d845d635c1ca5575bf8348438da40"
      },
      "inventory": {
        "git_blob": "da60033f4f8bbe4f38cf970a1e07bc3fdeffb27e",
        "bytes": 29520,
        "sha256": "6579a17d74cc8078da5d12cfcc65efb74a216202374ee3dee5a96855af3b9a18"
      },
      "activation": {
        "git_blob": "444d61dcceda0e57793edfc203f20c4484098512",
        "bytes": 1248,
        "sha256": "fc1ae9aee0942454bb72273c1ab9693a817c2a1958b00f96617f5f4765df9afc"
      },
      "custody": {
        "git_blob": "9e0a64706fcb9868662217209c242907f1a50c17",
        "bytes": 3900,
        "sha256": "2808e4498d476d356442a63b71ae883e7cac62d31d34ce8af9a0ffc50890d4ed"
      }
    },
    "custody": {
      "git_blob": "9e0a64706fcb9868662217209c242907f1a50c17",
      "bytes": 3900,
      "sha256": "2808e4498d476d356442a63b71ae883e7cac62d31d34ce8af9a0ffc50890d4ed"
    },
    "custody_record": {
      "schema": "P196_ROOT_NATIVE43_ORIGINAL_CUSTODY_V1",
      "status": "COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING",
      "origin": {
        "run_id": 53302757950,
        "job_id": 165072091656,
        "head": "a8194049c0770367327d02ff1a889342be784c0e",
        "stage": "5403fcf3706a0b57c2995f4b9865666f4ef2c50b",
        "attempt": 1,
        "run_number": 1
      },
      "run": {
        "git_blob": "0450aa32faa52e7ff6f60b66b51ac44cdbfc6059",
        "bytes": 13887,
        "sha256": "da12dd1a842b81cce593e661909c6167af0ee56dcebfabbea6544cfbe8746ee1"
      },
      "jobs": {
        "git_blob": "3de1e47baa8478e495829f0d87354ea78f54c116",
        "bytes": 2529,
        "sha256": "4ca6804fac5b917739769ac7f5e9ee72ad20bfaca7178e73bd9f37679d1995bb"
      },
      "result": {
        "git_blob": "40452bb98d56bf90f4586b142bca154bb51763c0",
        "bytes": 1112,
        "sha256": "592db3965ef254e5581b25adc427a6145d1d845d635c1ca5575bf8348438da40"
      },
      "inventory": {
        "git_blob": "da60033f4f8bbe4f38cf970a1e07bc3fdeffb27e",
        "bytes": 29520,
        "sha256": "6579a17d74cc8078da5d12cfcc65efb74a216202374ee3dee5a96855af3b9a18"
      },
      "activation_published": {
        "git_blob": "444d61dcceda0e57793edfc203f20c4484098512",
        "bytes": 1248,
        "sha256": "fc1ae9aee0942454bb72273c1ab9693a817c2a1958b00f96617f5f4765df9afc"
      },
      "activation_saved": {
        "git_blob": "3e2734ba115801e3f9cd1487c5b069e8dd78df3e",
        "bytes": 1248,
        "sha256": "8317dc8b8d222521bda2e3ff55a4f1135cb93cb7ad4151396b266274fdfa2031"
      },
      "activation_values_equal": true,
      "original_log": {
        "git_blob": "2eb7fd49b7bf6ca1826314a0d0bf8fd720a5a829",
        "bytes": 38338,
        "sha256": "6abeb2761ce527030f46dfc144107dc5427a4433353f42b43565b79ae04da5da"
      },
      "original_log_requests": 1,
      "log_entry": {
        "git_blob": "3474cdf7b2f9eaff2663ca8a668dae86cfa269b9",
        "bytes": 269,
        "sha256": "520f83fd74093ae3c967b7834c52416cef73240cf9ea3a967965e5ab45d71505"
      },
      "member_readback": {
        "git_blob": "1c39bb029ca944bb2e3e43331af11fbd25baee4e",
        "bytes": 45282,
        "sha256": "1cd4a6f12b35d2603923a19f6584b7fa72e657c85dde52df27627d4f0b50be49"
      },
      "current_members": 114,
      "current_bytes": 4978785,
      "raw_tree": "51a9033dfd583b56d6c3a80d1f2b2601d4363e1d",
      "physical_checkpoint": {
        "commit": "f40eab35dfac6141a0ab6a871ed45af3205a22ed",
        "tree": "d071c52d6c340007e8fc235f9c7e9b32c7ba9e7c",
        "parent": "1c7d26aba1cf4430747ce10f1d0b12d33e82dfe4",
        "prefix": "research/checkpoints/494839-finite196-native43/original"
      },
      "physical_readback": {
        "git_blob": "db8a1085994954c173b107c83c4622af30a2d107",
        "bytes": 48730,
        "sha256": "dace4eb837fc42fb196d08a7eb3e24dbc2bf1a5e5c343c95464a7194aa7bd161"
      },
      "prior_provider_compiler_invocations": 0,
      "source_compiler_invocations": 8,
      "imported_type_compiler_invocations": 7,
      "source_and_full_type_passes": 7,
      "public_types_passed": 19,
      "rejected_source_count": 1,
      "uninvoked_source_count": 1,
      "current_authority": {
        "providers": {
          "git_blob": "edaa482d5ba39ae82d226cb642a063af894c0633",
          "bytes": 1056947,
          "sha256": "347625a117442e7330607b2df33c4ea22e39e9180a48c7d3858d42209edfc777"
        },
        "current": {
          "git_blob": "99388247734025c8ff469ccea6333b5c40b81fb4",
          "bytes": 59573,
          "sha256": "4cd1a66e4e489d4f0b7ff5c35a5b91d729903fa441c2b1ed184336a976251768"
        },
        "adoption": {
          "git_blob": "06f99307115f6f6e67896cfc9f1b0f10065c856e",
          "bytes": 207311,
          "sha256": "2e4edb04d1bb97f47d76c7e2bdbbe4ddd8f35b7cfbd152b4d8029b15d8973c96"
        },
        "ratification": {
          "git_blob": "bfe4d3040d0a0d3058006cb046be0bfc92ee8c78",
          "bytes": 8269,
          "sha256": "a6c20a1eee21215c2b872355fc11ed945edecd4f3ff10f2447f7e1b73e3b8235"
        },
        "providers_count": 214,
        "current_source_exclusions": 1163,
        "total_object_bytes": 123699920,
        "status": "ACTUAL_ROOT_RATIFIED"
      },
      "admissions_claimed": 0,
      "findings": []
    },
    "activation_published": {
      "git_blob": "444d61dcceda0e57793edfc203f20c4484098512",
      "bytes": 1248,
      "sha256": "fc1ae9aee0942454bb72273c1ab9693a817c2a1958b00f96617f5f4765df9afc"
    },
    "activation_saved": {
      "git_blob": "3e2734ba115801e3f9cd1487c5b069e8dd78df3e",
      "bytes": 1248,
      "sha256": "8317dc8b8d222521bda2e3ff55a4f1135cb93cb7ad4151396b266274fdfa2031"
    },
    "whole_member_readback": {
      "git_blob": "1c39bb029ca944bb2e3e43331af11fbd25baee4e",
      "bytes": 45282,
      "sha256": "1cd4a6f12b35d2603923a19f6584b7fa72e657c85dde52df27627d4f0b50be49"
    },
    "physical_checkpoint": {
      "commit": "f40eab35dfac6141a0ab6a871ed45af3205a22ed",
      "tree": "d071c52d6c340007e8fc235f9c7e9b32c7ba9e7c",
      "parent": "1c7d26aba1cf4430747ce10f1d0b12d33e82dfe4",
      "prefix": "research/checkpoints/494839-finite196-native43/original"
    },
    "physical_readback": {
      "git_blob": "db8a1085994954c173b107c83c4622af30a2d107",
      "bytes": 48730,
      "sha256": "dace4eb837fc42fb196d08a7eb3e24dbc2bf1a5e5c343c95464a7194aa7bd161"
    },
    "raw_tree": {
      "git_blob": "cfe472f9e56962de8b716127c4841be25ea6a1e5",
      "bytes": 31439,
      "sha256": "b16564776385a2da92ebdabf433bccc4c6a173beda731b543f96715e4c543255"
    },
    "member_count": 114,
    "total_bytes": 4978785,
    "original_log": {
      "git_blob": "2eb7fd49b7bf6ca1826314a0d0bf8fd720a5a829",
      "bytes": 38338,
      "sha256": "6abeb2761ce527030f46dfc144107dc5427a4433353f42b43565b79ae04da5da"
    },
    "original_log_entry": {
      "git_blob": "3474cdf7b2f9eaff2663ca8a668dae86cfa269b9",
      "bytes": 269,
      "sha256": "520f83fd74093ae3c967b7834c52416cef73240cf9ea3a967965e5ab45d71505"
    },
    "original_log_requests": 1,
    "root_measured_partition": {
      "git_blob": "e1f937c6ed344531d8dad816f2bb215c4972ed62",
      "bytes": 6562,
      "sha256": "e174f344b983e202e87d3e085b252b5fe8a7b6088ed06b4d8aaa24d79bc4b224"
    },
    "physical_commit": "f40eab35dfac6141a0ab6a871ed45af3205a22ed"
  },
  "actual_physical_checkpoint": {
    "commit": "f40eab35dfac6141a0ab6a871ed45af3205a22ed",
    "tree": "d071c52d6c340007e8fc235f9c7e9b32c7ba9e7c",
    "parent": "1c7d26aba1cf4430747ce10f1d0b12d33e82dfe4",
    "paths": 249
  },
  "pre_entry_companion_checkpoint": {
    "commit": "783fc35185a044a013ca246524d1bd2014005d1b",
    "tree": "dbe889456fbc50a4b95cd116d9d30b486b546ed6",
    "parent": "a94cec94c961487ee7685616929a9ba5007ae2d7",
    "paths": 13
  },
  "pre_entry_companion_checkpoint_with_attempt": {
    "commit": "783fc35185a044a013ca246524d1bd2014005d1b",
    "tree": "dbe889456fbc50a4b95cd116d9d30b486b546ed6",
    "parent": "a94cec94c961487ee7685616929a9ba5007ae2d7",
    "paths": 13,
    "attempt": 1
  },
  "actual_companion_checkpoint": {
    "commit": "1147b3cc4eeff36cb3845a4931b032b8da2bd959",
    "tree": "cf3ef2d62303f19185ea9787505c4a3a12dd076f",
    "parent": "783fc35185a044a013ca246524d1bd2014005d1b",
    "paths": 149
  },
  "prepared_publication_checkpoint": {
    "commit": "08efb694dd4f5e0d1f9d2fbb5395f6abccb72696",
    "tree": "b4aa57c0265f085f464c457d550cf60e7442612f",
    "parent": "f9bda9f704b9a7228b99e70632634388b5b0b554",
    "paths": 20,
    "attempt": 1
  },
  "actual_member_prefix": "research/checkpoints/494839-finite196-native43/original/",
  "actual_metadata_prefix": "research/checkpoints/494839-finite196-native43/",
  "observer_execution": {
    "actual_observer_invocations": 1,
    "complete_results": 1,
    "valid_results": 1,
    "original_job_log_requests": 1
  },
  "current_native43_publication_history": {
    "schema": "P196_NATIVE43_ACTUAL_PUBLICATION_HISTORY_V1",
    "status": "ROOT_PUBLISHED_ONCE_ORIGINAL_CUSTODY_PENDING",
    "publisher": {
      "git_blob": "da797764afc65c515cbd0cfd365aaca0749137d6",
      "bytes": 5163,
      "sha256": "17a06bb0359e74d1ae473ce5c6fb6b7c65a24b23c6bf66493b32a5bbcd1b6159"
    },
    "entry": {
      "git_blob": "888900f122dd9bc2cf3a6a3c99cdef873dc2eaa4",
      "bytes": 1875,
      "sha256": "319409a0c56a525c041d01af058e3a46e2a8a3c2352118be23a24dcf32c09f0f"
    },
    "result": {
      "git_blob": "5a47c677d63208af939fb0ff4cbecb9598a0390e",
      "bytes": 349,
      "sha256": "2ce60172ad6473b033e7776f69dba1daef828084f70e88bbacd0b8bf75e3a419"
    },
    "receipt": null,
    "separate_receipt_qualification": "No separate publisher receipt has been supplied. The exact Root entry and successful publisher result are retained.",
    "stage": "5403fcf3706a0b57c2995f4b9865666f4ef2c50b",
    "head": "a8194049c0770367327d02ff1a889342be784c0e",
    "activation": {
      "git_blob": "444d61dcceda0e57793edfc203f20c4484098512",
      "bytes": 1248,
      "sha256": "fc1ae9aee0942454bb72273c1ab9693a817c2a1958b00f96617f5f4765df9afc"
    },
    "prepared_checkpoint": {
      "commit": "08efb694dd4f5e0d1f9d2fbb5395f6abccb72696",
      "tree": "b4aa57c0265f085f464c457d550cf60e7442612f",
      "parent": "f9bda9f704b9a7228b99e70632634388b5b0b554",
      "paths": 20,
      "attempt": 1
    },
    "prepared_checkpoint_readback": {
      "git_blob": "c4f9b491a6d8d1cc0da5f0888e13350c9fec3362",
      "bytes": 3892,
      "sha256": "831ff95d1c731e1cbd3a29d6907a9f5482e61d8ce435af9f361bcd17dd2fce83"
    },
    "actual_parent_checks": 6,
    "stage_qualification": "The prepared checkpoint/readback is CP808. The exact actual publisher parent comes from the published ACTIVATE and successful publisher result and is retained separately.",
    "publisher_invocations": 1,
    "native_activations": 1,
    "automatic_retry": false
  },
  "actual_complete_validation_preflight": {
    "status": "PASS_ACTUAL_COMPLETE_PINNED_DATA_VALIDATION",
    "checker": {
      "git_blob": "424020fe9660fabdc394caa1816be8aa7ae6da83",
      "bytes": 26859,
      "sha256": "6dd12690608a662f36798c908f1f07d930f9dfca163c14be5861124d74740140"
    },
    "input": {
      "git_blob": "21d5652b90b4e7709ccfc61455e7d7d38bda32aa",
      "bytes": 145965,
      "sha256": "c1d8130223707114a8b5ec41e0c4574a37bc68113a7b377b19e9b943439de60c"
    },
    "workflow": {
      "git_blob": "85fd0421ce4b7aea93db03bf6d230c5a3c290608",
      "bytes": 7247,
      "sha256": "0c81cb226be2f87d1281f0c07756f4a95ef79f45371a32b5ba077f60d2dade56"
    },
    "interface": {
      "git_blob": "4531a3ae834b96b3e0ae30e7bb19ab3ad1fe6471",
      "bytes": 12065,
      "sha256": "891e4ddb4edc426bd20855488d36f6bf62308ab186e088b9c008d4c9080f1860"
    },
    "result": {
      "git_blob": "e69bb583c6d7b84035ca5af1ef84ebf5574e72d3",
      "bytes": 948627,
      "sha256": "c29342d3e3d05c1ff1ecc5fa9ca4010570d809c5d34cd8e3966107fabd9cc02d"
    },
    "receipt": {
      "git_blob": "263c83acb6b2edebaedd5ce161d80119ad072ea6",
      "bytes": 5037,
      "sha256": "2370db1a9a37e9118c04ccc3e29d1ffa4ab2ff708aaaeef2681df749631ada77"
    },
    "envelope": {
      "git_blob": "529e0c0dcccf172190f66197d6c41adfc49b09af",
      "bytes": 1585,
      "sha256": "e09cf458dece372d636ebaa94b1f3542ce15f06aba4bf775eaa8fcc662154b3f"
    },
    "origin": {
      "run": 53302293439,
      "job": 165070624400,
      "head": "a6319f4530d21892f5deee953473b31f4ef7e07f",
      "attempt": 1,
      "run_number": 1
    },
    "entry": {
      "git_blob": "49055f521d8cc62d8049eef7390a51ff67ef98dc",
      "bytes": 4156,
      "sha256": "409567d9656be6e7e4e9208fd01f4753986e9b30ce44455de13b7bded31b019a"
    },
    "original_log": {
      "git_blob": "ffdb849fd6a37673c8b56c352ba5fa36d7256496",
      "bytes": 13541,
      "sha256": "22a32b924cf3b278ef24362f9cef6f94160db38bb5ba278005f5c0a02e24ea87"
    },
    "original_log_entry": {
      "git_blob": "eef2ce11b022d1b20d7e622f800a5b9832ea28ee",
      "bytes": 269,
      "sha256": "1efafe03d87b0c0d0e3df6ab08631d938f9e8ef9334c817e9f571b6168b40c6e"
    },
    "original_log_requests": 1,
    "exact_current_controller": {
      "git_blob": "67f5e99acd5317d7edef41e274bafe11582d9927",
      "bytes": 1302949,
      "sha256": "11f342cf409cee670fcb86240dd22756188eb5ad0e14457dfb70ac652fdb97ad"
    },
    "exact_current_manifest": {
      "git_blob": "342de7517188d1db1ce2ddbd2a469d2962df06d6",
      "bytes": 258086,
      "sha256": "7ab17801c2ef8aac09152bc5a0adcdbd6abec322a79c45be6d8c2b66ca665aed"
    },
    "actual": {
      "documents": 486,
      "document_bytes": 65971800,
      "selected_functions": 10,
      "require_evaluations": 5735,
      "require_by_function": {
        "check": 1000,
        "get_blob": 1476,
        "validate_inputs": 3259
      },
      "validate_inputs_sites": 1794,
      "unvisited_sites": 0,
      "cache_misses": 0,
      "index_AST_controls": 16,
      "findings": [],
      "counts": {
        "copied_object_bytes": 123699920,
        "copied_providers": 214,
        "driver_bytes": 20137,
        "drivers": 9,
        "new_sources": 9,
        "ordered_audits": 23,
        "public_types": 23,
        "source_bytes": 98758
      },
      "consumed_count": 1163
    },
    "execution": {
      "data_only_checker_invocations": 1,
      "extracted_validate_inputs_invocations": 1,
      "whole_controller_module_execution": 0,
      "controller_main_invocations": 0,
      "runtime_installs": 0,
      "provider_restores": 0,
      "source_compiler_invocations": 0,
      "imported_type_compiler_invocations": 0,
      "original_endpoint_requests": 0,
      "observer_invocations": 0,
      "adopter_invocations": 0,
      "publisher_invocations": 0
    },
    "index_AST_controls": {
      "status": "PASS_EXACT_FOUR_SHAPE_AST_BOUNDARY",
      "allowed_ast_dumps": [
        "Call(func=Attribute(value=Name(id='n43_prior_controller41', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='\\ndef '), BinOp(left=Call(func=Attribute(value=Name(id='n43_prior_controller41', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='def validate_inputs(')], keywords=[]), op=Add(), right=Constant(value=1))], keywords=[])",
        "Call(func=Attribute(value=Name(id='n43_prior_controller41', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='def validate_inputs(')], keywords=[])",
        "Call(func=Attribute(value=Name(id='n43_prior_controller42', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='\\ndef '), BinOp(left=Call(func=Attribute(value=Name(id='n43_prior_controller42', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='def validate_inputs(')], keywords=[]), op=Add(), right=Constant(value=1))], keywords=[])",
        "Call(func=Attribute(value=Name(id='n43_prior_controller42', ctx=Load()), attr='index', ctx=Load()), args=[Constant(value='def validate_inputs(')], keywords=[])"
      ],
      "positive_controls": 4,
      "negative_controls": 12,
      "comparisons": 16,
      "checks": [
        {
          "kind": "positive",
          "expression": "n43_prior_controller41.index(\"def validate_inputs(\")",
          "matched": true
        },
        {
          "kind": "positive",
          "expression": "n43_prior_controller41.index(\"\\ndef \", n43_prior_controller41.index(\"def validate_inputs(\") + 1)",
          "matched": true
        },
        {
          "kind": "positive",
          "expression": "n43_prior_controller42.index(\"def validate_inputs(\")",
          "matched": true
        },
        {
          "kind": "positive",
          "expression": "n43_prior_controller42.index(\"\\ndef \", n43_prior_controller42.index(\"def validate_inputs(\") + 1)",
          "matched": true
        },
        {
          "kind": "negative",
          "expression": "other.index(\"def validate_inputs(\")",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller43.index(\"def validate_inputs(\")",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller41.index(\"def main(\")",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller41.index(\"def validate_inputs(\", 0)",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller42.index(\"\\ndef \", 1)",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller41.index(\"\\ndef \", n43_prior_controller41.index(\"def validate_inputs(\") - 1)",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller41.index(\"\\ndef \", n43_prior_controller41.index(\"def validate_inputs(\") + 2)",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller41.index(\"\\ndef \", n43_prior_controller42.index(\"def validate_inputs(\") + 1)",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller42.index(\"def validate_inputs(\", start=0)",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller41.index(needle)",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "container.n43_prior_controller41.index(\"def validate_inputs(\")",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        },
        {
          "kind": "negative",
          "expression": "n43_prior_controller41.index(*needles)",
          "matched": true,
          "rejection": "Unapproved selected-function method: index"
        }
      ],
      "findings": [],
      "global_index_allowance": false,
      "expression_evaluations": 0,
      "controller_or_Lean_execution": 0
    },
    "prior_closed_failures": [
      {
        "git_blob": "9a2d4c0e13c5aad8c7050779442de2cf64fb105a",
        "bytes": 4303,
        "sha256": "1a012974afceef20fe1fe4dd4c2599be1de40813f3be3b35432e61733ad130b7"
      },
      {
        "git_blob": "7ba1a5bc7eae99f64fe86a4175dd90e9ae2c9843",
        "bytes": 4421,
        "sha256": "827185f2b3bb7ce800031f22a3bc130c2bc8e7819f60935daffdf642a3108771"
      }
    ],
    "total_distinct_data_gate_invocations": 3,
    "total_complete_validations_started": 1,
    "total_valid_complete_results": 1,
    "not_the_current_native_origin": true,
    "qualification": "Two prior gates stopped before validate_inputs. The new exact-helper gate completed once, with all predicates and AST controls verified. All three data-only routes are closed; no native/source/type/provider/runtime invocation occurred in any of them."
  },
  "actual_syntax_preflight": {
    "required": true,
    "enforced_by_current_workflow": {
      "git_blob": "e1600fc0ce5a35491cc4fd360ce25528da05b805",
      "bytes": 3115,
      "sha256": "8a97dc7c6fd53b186e97827467fd692dd0109356ccfb840051e385445743a93e"
    },
    "complete_controller_AST_parse_before_module_entry": true,
    "complete_controller_compile_without_module_execution_before_module_entry": true,
    "current_native_execution_not_yet_observed": false,
    "qualification": "The fixed native bootstrap requires complete controller AST/compile before module entry. The saved original job and complete native source/type artifacts are retained; no additional syntax invocation is performed.",
    "original_job": {
      "git_blob": "3de1e47baa8478e495829f0d87354ea78f54c116",
      "bytes": 2529,
      "sha256": "4ca6804fac5b917739769ac7f5e9ee72ad20bfaca7178e73bd9f37679d1995bb"
    },
    "original_result": {
      "git_blob": "40452bb98d56bf90f4586b142bca154bb51763c0",
      "bytes": 1112,
      "sha256": "592db3965ef254e5581b25adc427a6145d1d845d635c1ca5575bf8348438da40"
    }
  },
  "current_transport_history": {
    "retained_closed_native42": {
      "status": "PASS_EXACT_BOUNDED_CONTENTS_AND_GIT_BLOB_TRANSPORT",
      "checker": {
        "git_blob": "7bfc2d4a8a95aa89a2973d08630b50a4e2f6c335",
        "bytes": 14169,
        "sha256": "dbbecf1ae4afb0fdb82a471b2cbe6cfc8ca869ccc128ce20547c328ad2db6ee4"
      },
      "input": {
        "git_blob": "3e889b389ae954e64ef2661694eac331ac6b0c6e",
        "bytes": 8489,
        "sha256": "ca44c74c7a3a0d54b41c4b76c854fb89bd054f8194076c30a8a95b8a34bf891f"
      },
      "workflow": {
        "git_blob": "d393fe49c21687b64bb115c87ded79122c1713fa",
        "bytes": 7889,
        "sha256": "2929080b298d7bb3ad717d2b15fc3f145db0c9f67aeffec53f854235f7466f72"
      },
      "result": {
        "git_blob": "c5c17062af689169a26cf351a47ec4134d899392",
        "bytes": 21934,
        "sha256": "8dddd804d9b06330b30d4f7077f941abcfa43cafd871071585ec80adf8275798"
      },
      "envelope": {
        "git_blob": "14e94f4a1a88adf3b932743417923073341cf1a6",
        "bytes": 4557,
        "sha256": "f1c8299b29937073e4da1208353ada16ff788efc875dce06045d72bf54d9ca78"
      },
      "origin": {
        "run_id": 53290627039,
        "head": "fec2ff2fd4f17dce1a5fba17ca681edc51ba2c72",
        "attempt": 1,
        "run_number": 1
      },
      "comparisons": 203,
      "findings": [],
      "execution": {
        "checker_invocations": 1,
        "extracted_content_at_calls": 14,
        "actual_transport_GET_calls": 3,
        "automatic_retries": 0,
        "controller_module_execution": 0,
        "controller_main": 0,
        "activation_guard": 0,
        "validate_inputs": 0,
        "provider_restore": 0,
        "runtime_install": 0,
        "Lean_source": 0,
        "Lean_type": 0,
        "observer": 0,
        "adopter": 0,
        "git_ref_changes": 0
      },
      "details": {
        "original_large_error": "Prepared stage file",
        "new_small": {
          "git_blob": "1df3bc2d127e1cc92b3eb146eca5d1253bad936e",
          "bytes": 1248,
          "sha256": "68d0ee1aac57c9b4668f28f2e19ae690d35b00a9f31293b9d55ab2de70a8596b"
        },
        "new_large": {
          "git_blob": "1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9",
          "bytes": 1101688,
          "sha256": "f4a1194bb40119bd9b73de79673775d3bcdd67639f61e9e0a19815c59f213d27"
        },
        "manifest": {
          "git_blob": "adc1ed6db6300590a67071d5c074a47da2d7fe9e",
          "bytes": 235460,
          "sha256": "2840dca63f6790ba62aeb1303e9ec09073192af6cec16c6d748c7945ea41835e"
        },
        "corrected_controller": {
          "git_blob": "1633ba07cced23aa32f4491d12778960dd374425",
          "bytes": 1102842,
          "sha256": "b2658032b4068e34ed08185dbbfff2bd110e4f4be9011859d602a014a8f14910"
        },
        "validation_function": {
          "git_blob": "8a55e7f12cfda71cad5352745aa204c0e51f90b3",
          "bytes": 1069349,
          "sha256": "57454a5f14bc0c00a62b2193abf057d736eafedd5819c7d8002a2936def45937"
        },
        "negative_identity_controls": 11,
        "complete_controller_AST_and_compile_without_execution": true,
        "selected_function_names": [
          "require",
          "sha",
          "blobsha",
          "check",
          "identity",
          "request",
          "api_json",
          "content_at"
        ]
      },
      "complete_original_evidence": [
        {
          "path": "ACTIVATE_EXACT.json",
          "pin": {
            "git_blob": "1df3bc2d127e1cc92b3eb146eca5d1253bad936e",
            "bytes": 1248,
            "sha256": "68d0ee1aac57c9b4668f28f2e19ae690d35b00a9f31293b9d55ab2de70a8596b"
          }
        },
        {
          "path": "CONTROLLER_EXACT.py",
          "pin": {
            "git_blob": "1c86cdf1cfa439be7fcdd242d039b3bf88d0b7b9",
            "bytes": 1101688,
            "sha256": "f4a1194bb40119bd9b73de79673775d3bcdd67639f61e9e0a19815c59f213d27"
          }
        },
        {
          "path": "NETWORK_CONTENTS_ACTIVATE.json",
          "pin": {
            "git_blob": "6e9fc43520135cd17accd84bbc8a970ea22bc845",
            "bytes": 3013,
            "sha256": "5605c2c070ed4c044e2e1ad3c408db3a264ce20f565ad749466d390bbce7a5c0"
          }
        },
        {
          "path": "NETWORK_CONTENTS_CONTROLLER.json",
          "pin": {
            "git_blob": "4183b6794e17edaac49d036f314ad0e735064344",
            "bytes": 1294,
            "sha256": "2f8c91a5f28a4e767b218db7685e30f1e513c378d715b34cceca97a633273f0e"
          }
        },
        {
          "path": "NETWORK_GIT_BLOB_CONTROLLER.json",
          "pin": {
            "git_blob": "c55b4cb3449e6fa4c3fb355701a4137510c85626",
            "bytes": 1518176,
            "sha256": "24a464dcb88d4e3e2d520fbd86c80f1ceacc02759b82db8a825bc71f61fe2652"
          }
        }
      ],
      "not_the_current_native_origin": true,
      "root_receipt": {
        "git_blob": "e6892124ec435546bac0a635fc1fa57d6f876bfd",
        "bytes": 5240,
        "sha256": "690a5763f159c2a528a9bf01dfe3c5e5f62eb34c99d2fe3a25fb779f8a41c0bb"
      }
    },
    "corrected_content_at_literal_from_controller": {
      "git_blob": "1633ba07cced23aa32f4491d12778960dd374425",
      "bytes": 1102842,
      "sha256": "b2658032b4068e34ed08185dbbfff2bd110e4f4be9011859d602a014a8f14910"
    },
    "current_controller": {
      "git_blob": "67f5e99acd5317d7edef41e274bafe11582d9927",
      "bytes": 1302949,
      "sha256": "11f342cf409cee670fcb86240dd22756188eb5ad0e14457dfb70ac652fdb97ad"
    },
    "actual_current_transport_calls": null,
    "actual_current_transport_count_qualification": "No separate current transport-call counter was supplied; no count is inferred. The closed42 transport proof and exact current original evidence remain separate."
  },
  "native41_zero_entry_history": {
    "status": "ORIGINAL_PRE_VALIDATION_TRANSPORT_FAILURE_ALL_SIX_UNENTERED",
    "origin": {
      "run_id": 53289161123,
      "job_id": 165029389202,
      "head": "760eb845c3f6718937ae1630773763734cc45d65",
      "stage": "be64ecc7dba8e9a4793262302cc0210603a711bd",
      "attempt": 1,
      "run_number": 1
    },
    "activation": {
      "git_blob": "1df3bc2d127e1cc92b3eb146eca5d1253bad936e",
      "bytes": 1248,
      "sha256": "68d0ee1aac57c9b4668f28f2e19ae690d35b00a9f31293b9d55ab2de70a8596b"
    },
    "result": {
      "git_blob": "f16df6090ca184fc7f1ef34919ae6ad197c94cb9",
      "bytes": 1107,
      "sha256": "69a757908eea78ae900950c19aa48f849b599aac05fcd335b2ed5c9292ec71d8"
    },
    "inventory": {
      "git_blob": "87fa320622a2f0f7106a49b33558c8d46dd6f172",
      "bytes": 726,
      "sha256": "c69e4d80ef40cd931b3532c292ef32447f62e3e59ad631d41ed73eed1cc185a3"
    },
    "failure": {
      "git_blob": "301f838c816c5bcc61f049825948a3582a6697c7",
      "bytes": 1143,
      "sha256": "dc3f16bbd0ff4062fed420cc759b3f5f013546b3e77fdecff9cef58df396413d"
    },
    "root_original_log_git_blob": "bf288894b26b6a0d70ec97467b13ace858ed6d95",
    "original_log_requests": 1,
    "controller_entries": 1,
    "validate_inputs": 0,
    "runtime": 0,
    "provider_restore": 0,
    "source_entries": 0,
    "type_entries": 0,
    "consumed": 0,
    "admitted": 0,
    "observer_invocations": 0,
    "adopter_invocations": 0,
    "root_closure": {
      "git_blob": "e3d08168b9655bb25213c8574e422f28e641f65f",
      "bytes": 7270,
      "sha256": "c78ba2303fb8a8ea9116990677809c97fd3994e844fa47466be97e813027f6ab"
    },
    "retained_authority": {
      "providers": {
        "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
        "bytes": 1039165,
        "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
      },
      "current": {
        "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
        "bytes": 59705,
        "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
      },
      "adoption": {
        "git_blob": "b276ac1905e03f80bff725cf525a9a889fabb66d",
        "bytes": 186345,
        "sha256": "bd5e0b4b8180c20faec967a356d3974053dfce94bce595e2c36e6cd53f7ec776"
      },
      "ratification": {
        "git_blob": "c21e941b17b00ce3cb3aff229e74989cced9b706",
        "bytes": 3295,
        "sha256": "ca1e65ba032c4735772c58e3b7768f4d88c65bd1411a7fb69358788f11f967fe"
      }
    },
    "exact_six_source_driver_pairs": [
      {
        "index": 0,
        "module": "P196.OriginalMotifScalarCoreMiddlePacket",
        "source": {
          "git_blob": "9e7bf7114a9bd4e491359a79dbbd82b9a3c5e1bf",
          "bytes": 15345,
          "sha256": "7af989fafc6e7ff399660aa4029122c8778cf76aa1c75bd578d785b57a53b06d"
        },
        "driver": {
          "git_blob": "73af77b818a68508f459481e2a78a7242c395983",
          "bytes": 1687,
          "sha256": "ea08ebfa5d4759b445a98946b4174b61a74c78e672c7e0daf30d71fdf6e6df5e"
        }
      },
      {
        "index": 1,
        "module": "P196.OriginalMotifScalarCoreUniformCuts",
        "source": {
          "git_blob": "e86d09fba5bdea516679a243ba87e8d25156a1bd",
          "bytes": 8396,
          "sha256": "c0de4449b1e78fb407be935a94633b40dfa2413017998dd72d7c62df6dbf3a9c"
        },
        "driver": {
          "git_blob": "cc10c2d89def41f63f94f9db0731da79fd29188a",
          "bytes": 1859,
          "sha256": "eb9aeffd7b4f069efa958e7fbb74b3478021e4e2605b7fed16750cb3d8b2fcf2"
        }
      },
      {
        "index": 2,
        "module": "P196.OriginalMotifScalarLeftStockPositive",
        "source": {
          "git_blob": "bbc9134b4a2bbf0dbccfaf3c81218bfa85d64b4e",
          "bytes": 15707,
          "sha256": "d512bcb6135ab37df96fea244d55de94df4a45917076b28feec5f01cee0ff45f"
        },
        "driver": {
          "git_blob": "04f934f4d2b03feb9f9404208d2fdce358661a57",
          "bytes": 1723,
          "sha256": "fb33624b2709f3defc0691b77a36576611d085633069fb3d3b5bbb14e3bf58b2"
        }
      },
      {
        "index": 3,
        "module": "P196.OriginalMotifScalarPrefixStrip",
        "source": {
          "git_blob": "fd08f0e3b755b5b7fc9236ea6e03cf5097a33c1c",
          "bytes": 23838,
          "sha256": "6c2d8cab6a1fefaf3c14e06d9dc537e6aa6ec698fdb758632c337ac5e690b25f"
        },
        "driver": {
          "git_blob": "f732a14454c5dcd7323f11af415de20d546b3d88",
          "bytes": 3814,
          "sha256": "31419da23c9a347a35dbe27dddfa1959e6cf5f18569db18598098563d46f11e1"
        }
      },
      {
        "index": 4,
        "module": "P196.OriginalMotifScalarPrefixMinimal",
        "source": {
          "git_blob": "445d52dfd105f995f017da5082bd09c272e3063e",
          "bytes": 13803,
          "sha256": "17cf9997cdd3acfdc3f4b47fff5c16bed58981654d4302b149836774b6db4396"
        },
        "driver": {
          "git_blob": "3e5f92d252bfd699c30d9f0e1fec379d0ce67519",
          "bytes": 2689,
          "sha256": "6f53d9d393864fc065d9d996820eba527eb7da10edcb40635ac626c586569a08"
        }
      },
      {
        "index": 5,
        "module": "P196.OriginalMotifScalarFlatRegenerationBoundary",
        "source": {
          "git_blob": "d9229c80caa3f744f070d78c7d75a7b9be20d6c0",
          "bytes": 21106,
          "sha256": "cd1790d3806d097666c9b19bc0e39144e8aec9ffc553b01625494fb0d5b496a5"
        },
        "driver": {
          "git_blob": "dbc065f3416d5f1e0ba5c1906bba282c150d4503",
          "bytes": 1894,
          "sha256": "94d08719943280429d99dc31987f251bd5d0c257a8c99ef1813e13e2adf69866"
        }
      }
    ],
    "no_native41_adoption_invented": true
  },
  "frozen_manifest_identity": {
    "schema": "P196_FINITE196_NATIVE43_MANIFEST_V1",
    "checkpoint_root": "research/checkpoints/494839-finite196-native43",
    "workflow_path": ".github/workflows/research-494839-finite196-native43-once.yml",
    "activation_path": "research/checkpoints/494839-finite196-native43/ACTIVATE.json",
    "manifest": {
      "git_blob": "342de7517188d1db1ce2ddbd2a469d2962df06d6",
      "bytes": 258086,
      "sha256": "7ab17801c2ef8aac09152bc5a0adcdbd6abec322a79c45be6d8c2b66ca665aed"
    },
    "execution_identity_separate": false
  },
  "observer_static_review": {
    "peer": {
      "git_blob": "a57b22282a900c4a3dd082e89fb73ad00c1bf977",
      "bytes": 1342,
      "sha256": "f50a13a1618fef689c555c0c2036f7de4e30deae56a4c92d8e9f7f1129b51a03"
    },
    "checks": {
      "git_blob": "0a7d51a14d7ce9cd9f905302ad6accacb6731217",
      "bytes": 4410,
      "sha256": "b859c19e61f661e1f15c4202f38f6c8db035f029d0b9360414716856fa850214"
    },
    "comparisons": 41,
    "findings": []
  },
  "control_publisher": {
    "git_blob": "da797764afc65c515cbd0cfd365aaca0749137d6",
    "bytes": 5163,
    "sha256": "17a06bb0359e74d1ae473ce5c6fb6b7c65a24b23c6bf66493b32a5bbcd1b6159"
  },
  "actual_summary": {
    "admitted": 7,
    "consumed": 8,
    "rejected": 1,
    "source_rejected": 1,
    "held_source_objects": 0,
    "uninvoked": 1,
    "unresolved": 0,
    "no_source_entry": 0,
    "public_types": 19,
    "ordered_audits": 19,
    "new_object_bytes": 3949792
  },
  "derived_dimensions": {
    "providers": 221,
    "exclusions": 1171,
    "new_admissions": 7,
    "new_bytes": 3949792
  },
  "document_pins": {
    "plan": {
      "git_blob": "8091b194b3179bce46056ae2f1535b1df72f8921",
      "bytes": 1244445,
      "sha256": "958b8082ffdbdd5b0fd05e5d537bf624c50f216fdbf45eaea4e9311dd9d1b77f"
    },
    "prior_providers": {
      "git_blob": "edaa482d5ba39ae82d226cb642a063af894c0633",
      "bytes": 1056947,
      "sha256": "347625a117442e7330607b2df33c4ea22e39e9180a48c7d3858d42209edfc777"
    },
    "prior_consumption": {
      "git_blob": "99388247734025c8ff469ccea6333b5c40b81fb4",
      "bytes": 59573,
      "sha256": "4cd1a66e4e489d4f0b7ff5c35a5b91d729903fa441c2b1ed184336a976251768"
    },
    "prior_adoption": {
      "git_blob": "06f99307115f6f6e67896cfc9f1b0f10065c856e",
      "bytes": 207311,
      "sha256": "2e4edb04d1bb97f47d76c7e2bdbbe4ddd8f35b7cfbd152b4d8029b15d8973c96"
    },
    "prior_ratification": {
      "git_blob": "bfe4d3040d0a0d3058006cb046be0bfc92ee8c78",
      "bytes": 8269,
      "sha256": "a6c20a1eee21215c2b872355fc11ed945edecd4f3ff10f2447f7e1b73e3b8235"
    },
    "historical_native42_input_map": {
      "git_blob": "6f9d76484de48694267dc14a272dbfe774ce9408",
      "bytes": 39841,
      "sha256": "6b15ac2b81fe10b62795a2bc691de28dadd1f7fa1b587212e9647f688fd2682c"
    },
    "prior_adopter_entry": {
      "git_blob": "609d92f0d899525266b1312461e90af34c9a752a",
      "bytes": 1726,
      "sha256": "bd2787d6ea630456382ed552dd855f514e65db79835440f149f406e10d5e84dd"
    },
    "prior_adopter_receipt": {
      "git_blob": "c4851a9e924b099f5d8e3bed047f8af5c3dbbbf0",
      "bytes": 2724,
      "sha256": "34db23f01f60524a8e3f887679a59d5bbc5ac51e53f11ea3adedd3914b573f39"
    },
    "prior_adopter_peer": {
      "git_blob": "e1ad905185fea63a242b8d0f6b4b010e0ae7b522",
      "bytes": 2288,
      "sha256": "3b6a4489baabbbf26e609450e2d7f8fdd8bc5a7505bcfa32a9663d64874bf7d7"
    },
    "prior_adopter_postcheck": {
      "git_blob": "2eb69fd1de713a7db95a400d817b48f9b2fd4d07",
      "bytes": 3684,
      "sha256": "668f521f9933811209408900219afdd8438eb3363d5e690bea77ea62788619d3"
    },
    "prior_adopter_result": {
      "git_blob": "7ecd807e68b8c17daea9e7e3434b80b989b8ed73",
      "bytes": 2952992,
      "sha256": "13ae7d6450d0bc1e7c7a24e54fb029b160ff3a3d82e979b096e1b5830e303f99"
    },
    "observation": {
      "git_blob": "c1c14b0dddd1bc61c8270c0789abd85ef932d369",
      "bytes": 162319,
      "sha256": "b2da8b3a5bdac972dcee760b60a0808c12ebeafcc7b206806b1e3b3bc1c85a20"
    },
    "observer_input": {
      "git_blob": "2971ce8d7a7beb228c48ca1f45277df29df3f527",
      "bytes": 58340,
      "sha256": "ade8cc59c0b759cc3d000b33a834c875452864aec7bf580691b497be5e45e601"
    },
    "member_readback": {
      "git_blob": "1c39bb029ca944bb2e3e43331af11fbd25baee4e",
      "bytes": 45282,
      "sha256": "1cd4a6f12b35d2603923a19f6584b7fa72e657c85dde52df27627d4f0b50be49"
    },
    "physical_stage_readback": {
      "git_blob": "db8a1085994954c173b107c83c4622af30a2d107",
      "bytes": 48730,
      "sha256": "dace4eb837fc42fb196d08a7eb3e24dbc2bf1a5e5c343c95464a7194aa7bd161"
    },
    "pre_entry_companion_readback": {
      "git_blob": "6b3e8f76c6b9542a3048ec3ff96fcd765b2d6e77",
      "bytes": 2722,
      "sha256": "48d1108a6b0f048c5d1748065be6402b33996fc390f0b8ac3334bfae71086fd5"
    },
    "companion_stage_readback": {
      "git_blob": "7fd0e5dbc311de7e17a1a528030053fb52c5a793",
      "bytes": 31058,
      "sha256": "42a2bdede0b18653d633165430bfa0344720dd61b37fb4300215b40b7fa2dbfb"
    },
    "raw_tree_metadata": {
      "git_blob": "cfe472f9e56962de8b716127c4841be25ea6a1e5",
      "bytes": 31439,
      "sha256": "b16564776385a2da92ebdabf433bccc4c6a173beda731b543f96715e4c543255"
    },
    "observer_peer": {
      "git_blob": "a57b22282a900c4a3dd082e89fb73ad00c1bf977",
      "bytes": 1342,
      "sha256": "f50a13a1618fef689c555c0c2036f7de4e30deae56a4c92d8e9f7f1129b51a03"
    },
    "observer_entry": {
      "git_blob": "8bfaeda3cda2e5963ec3936aba5f84364a81641e",
      "bytes": 1770,
      "sha256": "c43b8ccffaad85fcb3cca1512c3c564c0a99e584958c06a795ed2ca05d7cc802"
    },
    "observer_receipt": {
      "git_blob": "d1c74ebb4728ddeb5ec043bed1a792e9dffe7180",
      "bytes": 3246,
      "sha256": "b918791f3c253928c69723e59c64811d82f8f21c8f0590cfddbce051bc8722a5"
    },
    "observer_interface": {
      "git_blob": "1be4d993fc4aae92ab5a395585337a9fa7cdea96",
      "bytes": 14820,
      "sha256": "00ef2fb677cd8e99ea7b80fa0df31022c51bf96dbcb94004e9a61eb3dd04df14"
    },
    "current_publication_entry": {
      "git_blob": "888900f122dd9bc2cf3a6a3c99cdef873dc2eaa4",
      "bytes": 1875,
      "sha256": "319409a0c56a525c041d01af058e3a46e2a8a3c2352118be23a24dcf32c09f0f"
    },
    "current_publication_result": {
      "git_blob": "5a47c677d63208af939fb0ff4cbecb9598a0390e",
      "bytes": 349,
      "sha256": "2ce60172ad6473b033e7776f69dba1daef828084f70e88bbacd0b8bf75e3a419"
    },
    "current_publisher_source": {
      "git_blob": "da797764afc65c515cbd0cfd365aaca0749137d6",
      "bytes": 5163,
      "sha256": "17a06bb0359e74d1ae473ce5c6fb6b7c65a24b23c6bf66493b32a5bbcd1b6159"
    },
    "current_stage_readback": {
      "git_blob": "c4f9b491a6d8d1cc0da5f0888e13350c9fec3362",
      "bytes": 3892,
      "sha256": "831ff95d1c731e1cbd3a29d6907a9f5482e61d8ce435af9f361bcd17dd2fce83"
    },
    "current_control_peer": {
      "git_blob": "a322e8b491708d27801ae4ba92ed38be4cecdb9b",
      "bytes": 5545,
      "sha256": "eba39e56e2a4fd8219ed9764b90e9b3842c715ffa994b2eca012e3dcbf9e1510"
    },
    "current_release": {
      "git_blob": "3b41895471b3b6af7349a5fc160b2384083eab72",
      "bytes": 1549,
      "sha256": "6d32df021bc48e7e59bcc06d2adfb7182d11b88ce8e130633de8a9d4fe30c4d5"
    },
    "current_manifest": {
      "git_blob": "342de7517188d1db1ce2ddbd2a469d2962df06d6",
      "bytes": 258086,
      "sha256": "7ab17801c2ef8aac09152bc5a0adcdbd6abec322a79c45be6d8c2b66ca665aed"
    },
    "current_validation_receipt": {
      "git_blob": "263c83acb6b2edebaedd5ce161d80119ad072ea6",
      "bytes": 5037,
      "sha256": "2370db1a9a37e9118c04ccc3e29d1ffa4ab2ff708aaaeef2681df749631ada77"
    },
    "current_validation_result": {
      "git_blob": "e69bb583c6d7b84035ca5af1ef84ebf5574e72d3",
      "bytes": 948627,
      "sha256": "c29342d3e3d05c1ff1ecc5fa9ca4010570d809c5d34cd8e3966107fabd9cc02d"
    },
    "current_validation_envelope": {
      "git_blob": "529e0c0dcccf172190f66197d6c41adfc49b09af",
      "bytes": 1585,
      "sha256": "e09cf458dece372d636ebaa94b1f3542ce15f06aba4bf775eaa8fcc662154b3f"
    },
    "original_log_entry": {
      "git_blob": "3474cdf7b2f9eaff2663ca8a668dae86cfa269b9",
      "bytes": 269,
      "sha256": "520f83fd74093ae3c967b7834c52416cef73240cf9ea3a967965e5ab45d71505"
    }
  },
  "current_custody_record": {
    "schema": "P196_ROOT_NATIVE43_ORIGINAL_CUSTODY_V1",
    "status": "COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING",
    "origin": {
      "run_id": 53302757950,
      "job_id": 165072091656,
      "head": "a8194049c0770367327d02ff1a889342be784c0e",
      "stage": "5403fcf3706a0b57c2995f4b9865666f4ef2c50b",
      "attempt": 1,
      "run_number": 1
    },
    "run": {
      "git_blob": "0450aa32faa52e7ff6f60b66b51ac44cdbfc6059",
      "bytes": 13887,
      "sha256": "da12dd1a842b81cce593e661909c6167af0ee56dcebfabbea6544cfbe8746ee1"
    },
    "jobs": {
      "git_blob": "3de1e47baa8478e495829f0d87354ea78f54c116",
      "bytes": 2529,
      "sha256": "4ca6804fac5b917739769ac7f5e9ee72ad20bfaca7178e73bd9f37679d1995bb"
    },
    "result": {
      "git_blob": "40452bb98d56bf90f4586b142bca154bb51763c0",
      "bytes": 1112,
      "sha256": "592db3965ef254e5581b25adc427a6145d1d845d635c1ca5575bf8348438da40"
    },
    "inventory": {
      "git_blob": "da60033f4f8bbe4f38cf970a1e07bc3fdeffb27e",
      "bytes": 29520,
      "sha256": "6579a17d74cc8078da5d12cfcc65efb74a216202374ee3dee5a96855af3b9a18"
    },
    "activation_published": {
      "git_blob": "444d61dcceda0e57793edfc203f20c4484098512",
      "bytes": 1248,
      "sha256": "fc1ae9aee0942454bb72273c1ab9693a817c2a1958b00f96617f5f4765df9afc"
    },
    "activation_saved": {
      "git_blob": "3e2734ba115801e3f9cd1487c5b069e8dd78df3e",
      "bytes": 1248,
      "sha256": "8317dc8b8d222521bda2e3ff55a4f1135cb93cb7ad4151396b266274fdfa2031"
    },
    "activation_values_equal": true,
    "original_log": {
      "git_blob": "2eb7fd49b7bf6ca1826314a0d0bf8fd720a5a829",
      "bytes": 38338,
      "sha256": "6abeb2761ce527030f46dfc144107dc5427a4433353f42b43565b79ae04da5da"
    },
    "original_log_requests": 1,
    "log_entry": {
      "git_blob": "3474cdf7b2f9eaff2663ca8a668dae86cfa269b9",
      "bytes": 269,
      "sha256": "520f83fd74093ae3c967b7834c52416cef73240cf9ea3a967965e5ab45d71505"
    },
    "member_readback": {
      "git_blob": "1c39bb029ca944bb2e3e43331af11fbd25baee4e",
      "bytes": 45282,
      "sha256": "1cd4a6f12b35d2603923a19f6584b7fa72e657c85dde52df27627d4f0b50be49"
    },
    "current_members": 114,
    "current_bytes": 4978785,
    "raw_tree": "51a9033dfd583b56d6c3a80d1f2b2601d4363e1d",
    "physical_checkpoint": {
      "commit": "f40eab35dfac6141a0ab6a871ed45af3205a22ed",
      "tree": "d071c52d6c340007e8fc235f9c7e9b32c7ba9e7c",
      "parent": "1c7d26aba1cf4430747ce10f1d0b12d33e82dfe4",
      "prefix": "research/checkpoints/494839-finite196-native43/original"
    },
    "physical_readback": {
      "git_blob": "db8a1085994954c173b107c83c4622af30a2d107",
      "bytes": 48730,
      "sha256": "dace4eb837fc42fb196d08a7eb3e24dbc2bf1a5e5c343c95464a7194aa7bd161"
    },
    "prior_provider_compiler_invocations": 0,
    "source_compiler_invocations": 8,
    "imported_type_compiler_invocations": 7,
    "source_and_full_type_passes": 7,
    "public_types_passed": 19,
    "rejected_source_count": 1,
    "uninvoked_source_count": 1,
    "current_authority": {
      "providers": {
        "git_blob": "edaa482d5ba39ae82d226cb642a063af894c0633",
        "bytes": 1056947,
        "sha256": "347625a117442e7330607b2df33c4ea22e39e9180a48c7d3858d42209edfc777"
      },
      "current": {
        "git_blob": "99388247734025c8ff469ccea6333b5c40b81fb4",
        "bytes": 59573,
        "sha256": "4cd1a66e4e489d4f0b7ff5c35a5b91d729903fa441c2b1ed184336a976251768"
      },
      "adoption": {
        "git_blob": "06f99307115f6f6e67896cfc9f1b0f10065c856e",
        "bytes": 207311,
        "sha256": "2e4edb04d1bb97f47d76c7e2bdbbe4ddd8f35b7cfbd152b4d8029b15d8973c96"
      },
      "ratification": {
        "git_blob": "bfe4d3040d0a0d3058006cb046be0bfc92ee8c78",
        "bytes": 8269,
        "sha256": "a6c20a1eee21215c2b872355fc11ed945edecd4f3ff10f2447f7e1b73e3b8235"
      },
      "providers_count": 214,
      "current_source_exclusions": 1163,
      "total_object_bytes": 123699920,
      "status": "ACTUAL_ROOT_RATIFIED"
    },
    "admissions_claimed": 0,
    "findings": []
  },
  "execution_by_author": {
    "observer": 0,
    "adopter": 0,
    "native": 0,
    "source": 0,
    "type": 0,
    "original_endpoints": 0,
    "refs": 0
  },
  "preserved_history_keys": [
    "prior_native32_observer_history",
    "prior_native33_zero_entry_history",
    "prior_native34_observer_execution",
    "prior_native34_ratification",
    "prior_native34_closed_routes",
    "prior_native34_data_adopter_history",
    "prior_native34_publication_history",
    "prior_native35_zero_entry_history",
    "prior_native36_zero_entry_history",
    "historical_native34_input",
    "prior_native37_observer_execution",
    "prior_native37_ratification",
    "prior_native37_closed_routes",
    "prior_native37_data_adopter_history",
    "prior_native37_publication_history",
    "prior_native37_complete_validation_preflight",
    "historical_native37_input",
    "historical_native37_input_map",
    "historical_native37_input_readback",
    "prior_native32_observer_execution",
    "prior_native32_ratification",
    "prior_native32_data_adopter_history",
    "prior_native32_publication_history",
    "prior_native31_observer_execution",
    "prior_native31_ratification",
    "prior_native31_data_adopter_history",
    "prior_native31_publication_history",
    "prior_native30_observer_execution",
    "prior_native30_ratification",
    "prior_native30_data_adopter_history",
    "prior_native30_publication_history",
    "prior_native29_observer_execution",
    "prior_native29_ratification",
    "prior_native29_data_adopter_history",
    "prior_native29_publication_history",
    "prior_native28_observer_execution",
    "prior_native28_ratification",
    "prior_native28_data_adopter_history",
    "prior_native28_publication_history",
    "prior_native27_observer_execution",
    "prior_native27_ratification",
    "prior_native27_data_adopter_history",
    "prior_native27_publication_history",
    "prior_native26_observer_execution",
    "prior_native26_ratification",
    "prior_native26_data_adopter_history",
    "prior_native26_publication_history",
    "prior_native24_observer_execution",
    "prior_native24_ratification",
    "prior_native24_data_adopter_history",
    "prior_native24_publication_history",
    "prior_native25_zero_entry_history",
    "prior_native23_observer_execution",
    "prior_native23_ratification",
    "prior_native23_publication_history",
    "prior_native22_observer_execution",
    "prior_native22_ratification",
    "prior_native21_observer_execution",
    "prior_native21_ratification",
    "prior_native20_observer_execution",
    "prior_native20_ratification",
    "prior_native19_observer_execution",
    "prior_native19_ratification",
    "prior_native18_observer_execution",
    "prior_native18_ratification",
    "prior_native17_observer_execution",
    "prior_native17_ratification",
    "prior_native16_observer_execution",
    "prior_native16_observer_error_history",
    "prior_native16_ratification",
    "prior_native12_adoption",
    "prior_held_base_safety_adoption",
    "historical_native11_pre_entry",
    "prior_actual203",
    "prior_current1146",
    "prior_native38_adoption",
    "prior_native38_ratification",
    "prior_native38_observer_execution",
    "prior_native38_observer_result",
    "prior_native38_actual_observer_receipt",
    "prior_native38_data_adopter_history",
    "prior_native38_publication_history",
    "prior_native38_complete_validation_preflight",
    "prior_native38_syntax_only_preflight",
    "prior_native38_closed_routes",
    "historical_native38_source",
    "historical_native38_bindings",
    "historical_native38_input_map",
    "prior_actual205",
    "prior_held_type_adoption",
    "prior_held_type_ratification",
    "prior_held_type_actual_receipt",
    "prior_held_type_actual_entry",
    "prior_held_type_actual_result",
    "prior_held_type_peer",
    "prior_held_type_postcheck",
    "prior_held_type_observer_history",
    "prior_held_type_ratification_record",
    "prior_provider_scopes_unchanged",
    "prior_actual208",
    "prior_current1152",
    "prior_native39_adoption",
    "prior_native39_ratification",
    "prior_native39_ratification_record",
    "prior_native39_observer_execution",
    "prior_native39_observer_result",
    "prior_native39_actual_observer_entry",
    "prior_native39_actual_observer_receipt",
    "prior_native39_data_adopter_history",
    "prior_native39_publication_history",
    "prior_native39_complete_validation_preflight",
    "prior_native39_syntax_only_preflight",
    "prior_native39_original_execution_authority",
    "prior_native39_concurrent_held_qualification_union",
    "prior_native39_plan_closed_route_snapshot",
    "historical_native39_source",
    "historical_native39_bindings",
    "historical_native39_input_map",
    "native40_route_owner",
    "prior_actual211",
    "prior_current1158",
    "prior_native40_adoption",
    "prior_native40_ratification",
    "prior_native40_ratification_record",
    "prior_native40_observer_execution",
    "prior_native40_observer_result",
    "prior_native40_actual_observer_entry",
    "prior_native40_actual_observer_receipt",
    "prior_native40_data_adopter_history",
    "prior_native40_publication_history",
    "prior_native40_complete_validation_preflight",
    "prior_native40_syntax_only_preflight",
    "prior_native40_original_execution_authority",
    "prior_native40_plan_closed_route_snapshot",
    "historical_native40_source",
    "historical_native40_bindings",
    "historical_native40_input_map",
    "prior_native41_zero_entry_history",
    "native42_transport_history",
    "no_native41_adoption_invented",
    "native42_route_owner"
  ],
  "records": {
    "prior_ratification": {
      "schema": "P196_ROOT_ACTUAL214_AUTHORITY_RATIFICATION_V1",
      "status": "ROOT_RATIFIED_ACTUAL42_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL211",
      "prior_authority": {
        "adoption": {
          "git_blob": "b276ac1905e03f80bff725cf525a9a889fabb66d",
          "bytes": 186345,
          "sha256": "bd5e0b4b8180c20faec967a356d3974053dfce94bce595e2c36e6cd53f7ec776"
        },
        "current": {
          "git_blob": "75b54240bc08a790bf810b43777431100cd7206f",
          "bytes": 59705,
          "sha256": "26867a7ba93fca77e6c49f483f61ec4ec77b3fb0ea21722e8d3c7a1e13057e36"
        },
        "providers": {
          "git_blob": "d84dfa7fdc54cc4f380484c29b5cd51100a5a661",
          "bytes": 1039165,
          "sha256": "9bb244b9040c57085c45f19a840c5ceda86adf8b1169c44750b5ac703cf0821f"
        },
        "ratification": {
          "git_blob": "c21e941b17b00ce3cb3aff229e74989cced9b706",
          "bytes": 3295,
          "sha256": "ca1e65ba032c4735772c58e3b7768f4d88c65bd1411a7fb69358788f11f967fe"
        },
        "providers_count": 211,
        "current_source_exclusions": 1158,
        "total_object_bytes": 120604416,
        "status": "ACTUAL_ROOT_RATIFIED"
      },
      "adoption": {
        "git_blob": "06f99307115f6f6e67896cfc9f1b0f10065c856e",
        "bytes": 207311,
        "sha256": "2e4edb04d1bb97f47d76c7e2bdbbe4ddd8f35b7cfbd152b4d8029b15d8973c96"
      },
      "current": {
        "git_blob": "99388247734025c8ff469ccea6333b5c40b81fb4",
        "bytes": 59573,
        "sha256": "4cd1a66e4e489d4f0b7ff5c35a5b91d729903fa441c2b1ed184336a976251768"
      },
      "providers": {
        "git_blob": "edaa482d5ba39ae82d226cb642a063af894c0633",
        "bytes": 1056947,
        "sha256": "347625a117442e7330607b2df33c4ea22e39e9180a48c7d3858d42209edfc777"
      },
      "actual_adopter_receipt": {
        "git_blob": "c4851a9e924b099f5d8e3bed047f8af5c3dbbbf0",
        "bytes": 2724,
        "sha256": "34db23f01f60524a8e3f887679a59d5bbc5ac51e53f11ea3adedd3914b573f39"
      },
      "actual_adopter_result": {
        "git_blob": "7ecd807e68b8c17daea9e7e3434b80b989b8ed73",
        "bytes": 2952992,
        "sha256": "13ae7d6450d0bc1e7c7a24e54fb029b160ff3a3d82e979b096e1b5830e303f99"
      },
      "root_postcheck": {
        "git_blob": "2eb69fd1de713a7db95a400d817b48f9b2fd4d07",
        "bytes": 3684,
        "sha256": "668f521f9933811209408900219afdd8438eb3363d5e690bea77ea62788619d3"
      },
      "actual_observer_receipt": {
        "git_blob": "8788511457ec697f051f306cd52a83c89b55f94e",
        "bytes": 1174,
        "sha256": "7bf3a59a354b94b0b75a6c5dd92280024e20b676db5f19419100cf5b7ac9fb4a"
      },
      "actual_observer_result": {
        "git_blob": "a2b437bff702fae39230f190e12f436d0a321880",
        "bytes": 91368,
        "sha256": "507376dd8b20c296eed68ac40f3c5aca3358770dcab4c8fa7af8007df33ee8ff"
      },
      "whole_member_readback": {
        "git_blob": "dedd4500ab0435a352ba912438798415c40a6647",
        "bytes": 26125,
        "sha256": "73c37850b7d87e9272cabf3d19bccc4c37e56da58662644797b82c31898add01"
      },
      "original_custody": {
        "git_blob": "6e2248bf5f0b31b69f5d844557c553b9931c3dbb",
        "bytes": 3898,
        "sha256": "8d20e89bda9675a4613634fa1bad518cd94a9e0715e43b806c4b336d81305ac0"
      },
      "original_run": 53290980470,
      "original_job": 165035133372,
      "original_head": "565d9561bfa842de20c3a27aaa20b37bd3a967cb",
      "admitted_modules": [
        {
          "module": "P196.OriginalMotifScalarCoreMiddlePacket",
          "source": {
            "git_blob": "9e7bf7114a9bd4e491359a79dbbd82b9a3c5e1bf",
            "bytes": 15345,
            "sha256": "7af989fafc6e7ff399660aa4029122c8778cf76aa1c75bd578d785b57a53b06d"
          },
          "object": {
            "bytes": 1045792,
            "git_blob": "5c5b8d41a405abc63e38dd13f4d41393b2c4d211",
            "sha256": "095abada916e63075831fece193a9ea9d783fc805b27c2f6ec68127c7078a2bc"
          },
          "ordered_type_audits": [
            "P196.OriginalMotifScalarCoreMiddlePacket.middlePacket",
            "P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_decimal_digit",
            "P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_middle_packets_zero"
          ],
          "printed_axioms": [
            {
              "declaration": "P196.OriginalMotifScalarCoreMiddlePacket.middlePacket",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_decimal_digit",
              "axioms": [
                "propext",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_middle_packets_zero",
              "axioms": [
                "propext",
                "Quot.sound"
              ]
            }
          ]
        },
        {
          "module": "P196.OriginalMotifScalarLeftStockPositive",
          "source": {
            "git_blob": "bbc9134b4a2bbf0dbccfaf3c81218bfa85d64b4e",
            "bytes": 15707,
            "sha256": "d512bcb6135ab37df96fea244d55de94df4a45917076b28feec5f01cee0ff45f"
          },
          "object": {
            "bytes": 934552,
            "git_blob": "395b9b7ef5037254a9a0417597e063635c0cc245",
            "sha256": "a08bfb17a22c5db71742ecf6dffa49a609b575331baebb55b980fa1b36c5f3ff"
          },
          "ordered_type_audits": [
            "P196.OriginalMotifScalarLeftStockPositive.leftStock",
            "P196.OriginalMotifScalarLeftStockPositive.scalar_growth_left_stock_pos",
            "P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_stock_pos",
            "P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_last"
          ],
          "printed_axioms": [
            {
              "declaration": "P196.OriginalMotifScalarLeftStockPositive.leftStock",
              "axioms": []
            },
            {
              "declaration": "P196.OriginalMotifScalarLeftStockPositive.scalar_growth_left_stock_pos",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_stock_pos",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_last",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            }
          ]
        },
        {
          "module": "P196.OriginalMotifScalarFlatRegenerationBoundary",
          "source": {
            "git_blob": "d9229c80caa3f744f070d78c7d75a7b9be20d6c0",
            "bytes": 21106,
            "sha256": "cd1790d3806d097666c9b19bc0e39144e8aec9ffc553b01625494fb0d5b496a5"
          },
          "object": {
            "bytes": 1115160,
            "git_blob": "011133363b07616dd1ffc8d7aead30d598dbd021",
            "sha256": "a44a8a4137f9c2b7ca97f28190abe0910bdcb1a500975e217dde32acc7930777"
          },
          "ordered_type_audits": [
            "P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_six_eight",
            "P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_twelve_ten"
          ],
          "printed_axioms": [
            {
              "declaration": "P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_six_eight",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            },
            {
              "declaration": "P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_twelve_ten",
              "axioms": [
                "propext",
                "Classical.choice",
                "Quot.sound"
              ]
            }
          ]
        }
      ],
      "counts": {
        "original_runtime_providers": 211,
        "prior_providers": 211,
        "admitted": 3,
        "providers": 214,
        "entered": 5,
        "rejected": 2,
        "source_rejected": 2,
        "held_source_objects": 0,
        "held_source_object_bytes": 0,
        "uninvoked": 1,
        "unresolved": 0,
        "no_source_entry": 0,
        "exclusions": 1163,
        "new_public_types": 9,
        "new_ordered_audits": 9,
        "total_object_bytes": 123699920,
        "held_source_consumption_delta": 0
      },
      "first211_complete_rows_literal": true,
      "recompilation_of_admitted_sources_authorized": false,
      "global_status": {
        "original196": "OPEN",
        "unrestricted_all_N_DFA": "OPEN"
      },
      "qualification": "Only exact original Lean4.19 source and imported complete-type passes with permitted printed axioms are admitted. Two failed source attempts and one uninvoked dependent are not mathematical results."
    },
    "prior_adopter_entry": {
      "schema": "P196_ROOT_NATIVE42_ADOPTER_ENTRY_V1",
      "status": "SOLE_ACTUAL_DATA_ONLY_ADOPTER_ENTRY_AUTHORIZED",
      "source": {
        "git_blob": "0e0d2e9185d6866a90aa5d9d8be3435b34508a04",
        "bytes": 815765,
        "sha256": "be7d0169caf3b2d93eaab173fd3ee53d0b84a69d751e837ac1ab256e1a0ce316"
      },
      "bindings": {
        "git_blob": "5243ab0faa1b34009a12cf28b4864625b45e9b93",
        "bytes": 88026,
        "sha256": "2226e51c3384efe2aec02fbdae9f3444eebd73ed0dca4281f6698c3b6abf7edb"
      },
      "input_map": {
        "git_blob": "6f9d76484de48694267dc14a272dbfe774ce9408",
        "bytes": 39841,
        "sha256": "6b15ac2b81fe10b62795a2bc691de28dadd1f7fa1b587212e9647f688fd2682c"
      },
      "peer": {
        "git_blob": "e1ad905185fea63a242b8d0f6b4b010e0ae7b522",
        "bytes": 2288,
        "sha256": "3b6a4489baabbbf26e609450e2d7f8fdd8bc5a7505bcfa32a9663d64874bf7d7"
      },
      "actual_observation": {
        "git_blob": "a2b437bff702fae39230f190e12f436d0a321880",
        "bytes": 91368,
        "sha256": "507376dd8b20c296eed68ac40f3c5aca3358770dcab4c8fa7af8007df33ee8ff"
      },
      "observer_receipt": {
        "git_blob": "8788511457ec697f051f306cd52a83c89b55f94e",
        "bytes": 1174,
        "sha256": "7bf3a59a354b94b0b75a6c5dd92280024e20b676db5f19419100cf5b7ac9fb4a"
      },
      "input_schema": "P196_FINITE196_NATIVE42_ADOPTION_BUILDER_INPUT_V1",
      "whole_input_documents": 169,
      "unique_input_bytes": 32840755,
      "original_physical_checkpoint": "7b1c72300be61392dda59bf551242be6a3cf3943",
      "companion_checkpoint": "928ffcd0448fc67408240043bfb52bb6f499c345",
      "prior_current_adopter_invocations": 0,
      "separate_validation_invocations": 0,
      "old_adopter_reentries": 0,
      "source_compiler_invocations": 0,
      "original_endpoint_requests": 0,
      "automatic_reentry_allowed": false
    },
    "prior_adopter_receipt": {
      "schema": "P196_ROOT_NATIVE42_ACTUAL_ADOPTER_RECEIPT_V1",
      "status": "ACTUAL_DATA_ONLY_ADOPTER_ONCE_COMPLETED",
      "source": {
        "git_blob": "0e0d2e9185d6866a90aa5d9d8be3435b34508a04",
        "bytes": 815765,
        "sha256": "be7d0169caf3b2d93eaab173fd3ee53d0b84a69d751e837ac1ab256e1a0ce316"
      },
      "bindings": {
        "git_blob": "5243ab0faa1b34009a12cf28b4864625b45e9b93",
        "bytes": 88026,
        "sha256": "2226e51c3384efe2aec02fbdae9f3444eebd73ed0dca4281f6698c3b6abf7edb"
      },
      "input_map": {
        "git_blob": "6f9d76484de48694267dc14a272dbfe774ce9408",
        "bytes": 39841,
        "sha256": "6b15ac2b81fe10b62795a2bc691de28dadd1f7fa1b587212e9647f688fd2682c"
      },
      "peer": {
        "git_blob": "e1ad905185fea63a242b8d0f6b4b010e0ae7b522",
        "bytes": 2288,
        "sha256": "3b6a4489baabbbf26e609450e2d7f8fdd8bc5a7505bcfa32a9663d64874bf7d7"
      },
      "actual_entry": {
        "git_blob": "609d92f0d899525266b1312461e90af34c9a752a",
        "bytes": 1726,
        "sha256": "bd2787d6ea630456382ed552dd855f514e65db79835440f149f406e10d5e84dd"
      },
      "actual_result": {
        "git_blob": "7ecd807e68b8c17daea9e7e3434b80b989b8ed73",
        "bytes": 2952992,
        "sha256": "13ae7d6450d0bc1e7c7a24e54fb029b160ff3a3d82e979b096e1b5830e303f99"
      },
      "postcheck": {
        "git_blob": "2eb69fd1de713a7db95a400d817b48f9b2fd4d07",
        "bytes": 3684,
        "sha256": "668f521f9933811209408900219afdd8438eb3363d5e690bea77ea62788619d3"
      },
      "actual_invocations": 1,
      "validation": {
        "current_comparisons": 1433,
        "current_findings": [],
        "retained_native40_complete_validation": true
      },
      "derived": {
        "adoption": {
          "git_blob": "06f99307115f6f6e67896cfc9f1b0f10065c856e",
          "bytes": 207311,
          "sha256": "2e4edb04d1bb97f47d76c7e2bdbbe4ddd8f35b7cfbd152b4d8029b15d8973c96"
        },
        "current": {
          "git_blob": "99388247734025c8ff469ccea6333b5c40b81fb4",
          "bytes": 59573,
          "sha256": "4cd1a66e4e489d4f0b7ff5c35a5b91d729903fa441c2b1ed184336a976251768"
        },
        "providers": {
          "git_blob": "edaa482d5ba39ae82d226cb642a063af894c0633",
          "bytes": 1056947,
          "sha256": "347625a117442e7330607b2df33c4ea22e39e9180a48c7d3858d42209edfc777"
        }
      },
      "counts": {
        "original_runtime_providers": 211,
        "prior_providers": 211,
        "admitted": 3,
        "providers": 214,
        "entered": 5,
        "rejected": 2,
        "source_rejected": 2,
        "held_source_objects": 0,
        "held_source_object_bytes": 0,
        "uninvoked": 1,
        "unresolved": 0,
        "no_source_entry": 0,
        "exclusions": 1163,
        "new_public_types": 9,
        "new_ordered_audits": 9,
        "total_object_bytes": 123699920,
        "held_source_consumption_delta": 0
      },
      "original_endpoint_requests": 0,
      "native_invocations": 0,
      "old_adopter_reentry": 0
    },
    "prior_adopter_peer": {
      "schema": "P196_ROOT_NATIVE42_ADOPTER_PEER_V1",
      "status": "CLOSED_EXACT_ACTUAL_OBSERVATION_READY_FOR_SOLE_ADOPTER_ENTRY",
      "source": {
        "git_blob": "0e0d2e9185d6866a90aa5d9d8be3435b34508a04",
        "bytes": 815765,
        "sha256": "be7d0169caf3b2d93eaab173fd3ee53d0b84a69d751e837ac1ab256e1a0ce316"
      },
      "bindings": {
        "git_blob": "5243ab0faa1b34009a12cf28b4864625b45e9b93",
        "bytes": 88026,
        "sha256": "2226e51c3384efe2aec02fbdae9f3444eebd73ed0dca4281f6698c3b6abf7edb"
      },
      "input_map": {
        "git_blob": "6f9d76484de48694267dc14a272dbfe774ce9408",
        "bytes": 39841,
        "sha256": "6b15ac2b81fe10b62795a2bc691de28dadd1f7fa1b587212e9647f688fd2682c"
      },
      "inverse": {
        "git_blob": "d79ea77e3d2e6934f9b273b9ba0e3660aa893680",
        "bytes": 219624,
        "sha256": "26a2c5de92b217c85d244df31b6df941e21614025328c3cefe89dcaa57615b0b"
      },
      "static_checker": {
        "git_blob": "71e28cba0f85a0dc18cc752213b91c347f155251",
        "bytes": 25451,
        "sha256": "60bc3247a37713c175c449f6f10a63e9b272fa82cdc440c3f0adc6b0872b896d"
      },
      "static_input_map": {
        "git_blob": "05def32480e0046156ba59691ffa1dee80685d0d",
        "bytes": 9977,
        "sha256": "0ce3926b18d12a09b98c9d96613514965ce04d42f39ee21caca923beb0f81d87"
      },
      "static_checks": {
        "git_blob": "26ca6942298d5e844272700f273df96d2acc629b",
        "bytes": 69853,
        "sha256": "2a6a596cf7204d2d88ef19bcced3216d07a5dfaa40e66e150f8e24a3fc234a7d"
      },
      "comparisons": 715,
      "findings": [],
      "Root_equal_author": true,
      "actual_observation": {
        "git_blob": "a2b437bff702fae39230f190e12f436d0a321880",
        "bytes": 91368,
        "sha256": "507376dd8b20c296eed68ac40f3c5aca3358770dcab4c8fa7af8007df33ee8ff"
      },
      "complete_input_documents": 169,
      "complete_input_unique_bytes": 32840755,
      "source_prefix": "Complete old verifier prefix retained literally; new current verifier/builder does not execute any prior builder.",
      "expected_current_partition": {
        "candidate_sources": 3,
        "candidate_public_types": 9,
        "consumed": 5,
        "source_rejected": 2,
        "uninvoked": 1,
        "prior_providers": 211,
        "prospective_providers": 214,
        "prior_current": 1158,
        "prospective_current": 1163
      },
      "actual_adopter_invocations": 0,
      "source_compiler_invocations": 0,
      "original_endpoint_requests": 0
    },
    "prior_adopter_postcheck": {
      "schema": "P196_ROOT_NATIVE42_ADOPTER_POSTCHECK_V1",
      "comparisons": 28,
      "checks": [
        {
          "name": "Actual result status",
          "pass": true
        },
        {
          "name": "Actual validation",
          "pass": true
        },
        {
          "name": "Whole derived adoption",
          "pass": true
        },
        {
          "name": "Complete parsed adoption",
          "pass": true
        },
        {
          "name": "Whole derived current",
          "pass": true
        },
        {
          "name": "Complete parsed current",
          "pass": true
        },
        {
          "name": "Whole derived providers",
          "pass": true
        },
        {
          "name": "Complete parsed providers",
          "pass": true
        },
        {
          "name": "Literal first211 rows",
          "pass": true
        },
        {
          "name": "214 exact provider count",
          "pass": true
        },
        {
          "name": "Unique provider modules",
          "pass": true
        },
        {
          "name": "Exact object bytes",
          "pass": true
        },
        {
          "name": "Only three admissions",
          "pass": true
        },
        {
          "name": "Candidate source P196.OriginalMotifScalarCoreMiddlePacket",
          "pass": true
        },
        {
          "name": "Candidate object P196.OriginalMotifScalarCoreMiddlePacket",
          "pass": true
        },
        {
          "name": "Candidate source P196.OriginalMotifScalarLeftStockPositive",
          "pass": true
        },
        {
          "name": "Candidate object P196.OriginalMotifScalarLeftStockPositive",
          "pass": true
        },
        {
          "name": "Candidate source P196.OriginalMotifScalarFlatRegenerationBoundary",
          "pass": true
        },
        {
          "name": "Candidate object P196.OriginalMotifScalarFlatRegenerationBoundary",
          "pass": true
        },
        {
          "name": "Nine complete public types",
          "pass": true
        },
        {
          "name": "No sorry/native-reduction audits",
          "pass": true
        },
        {
          "name": "Current1163 unique",
          "pass": true
        },
        {
          "name": "All prior1158 retained",
          "pass": true
        },
        {
          "name": "Exactly five current consumptions",
          "pass": true
        },
        {
          "name": "Minimal remains unconsumed",
          "pass": true
        },
        {
          "name": "Two rejected sources not adopted",
          "pass": true
        },
        {
          "name": "Complete partial partition",
          "pass": true
        },
        {
          "name": "No native or original endpoint by adopter",
          "pass": true
        }
      ],
      "findings": [],
      "source": {
        "git_blob": "0e0d2e9185d6866a90aa5d9d8be3435b34508a04",
        "bytes": 815765,
        "sha256": "be7d0169caf3b2d93eaab173fd3ee53d0b84a69d751e837ac1ab256e1a0ce316"
      },
      "result": {
        "git_blob": "7ecd807e68b8c17daea9e7e3434b80b989b8ed73",
        "bytes": 2952992,
        "sha256": "13ae7d6450d0bc1e7c7a24e54fb029b160ff3a3d82e979b096e1b5830e303f99"
      },
      "counts": {
        "original_runtime_providers": 211,
        "prior_providers": 211,
        "admitted": 3,
        "providers": 214,
        "entered": 5,
        "rejected": 2,
        "source_rejected": 2,
        "held_source_objects": 0,
        "held_source_object_bytes": 0,
        "uninvoked": 1,
        "unresolved": 0,
        "no_source_entry": 0,
        "exclusions": 1163,
        "new_public_types": 9,
        "new_ordered_audits": 9,
        "total_object_bytes": 123699920,
        "held_source_consumption_delta": 0
      },
      "correction": {
        "previous_attempt": {
          "git_blob": "854593f3a933500d5fc93e8792b06d4f180b59d9",
          "bytes": 3334,
          "sha256": "874ce565c8048ba6d536781b5de54609f823237bf5d0597d18e455a26dbc4130"
        },
        "reason": "Provider public_types is a validated integer count, not an array. Count and exact ordered type/source audit declaration lists are checked here. No adopter or original endpoint was re-entered."
      }
    },
    "observer_peer": {
      "schema": "P196_ROOT_NATIVE43_BOUND_OBSERVER_DISTINCT_PEER_V1",
      "status": "CLOSED_DISTINCT_BOUND_PLAN_REVIEW_PENDING_ACTUAL_OBSERVER",
      "subject": {
        "source": {
          "git_blob": "a84c80e0389099cfefaef1f4f00f31ade971f453",
          "bytes": 30537,
          "sha256": "e715d99c5b3aa8ef41af1ef94958b101c561a2f0a679e47c2a86307bde5313ad"
        },
        "plan": {
          "git_blob": "8091b194b3179bce46056ae2f1535b1df72f8921",
          "bytes": 1244445,
          "sha256": "958b8082ffdbdd5b0fd05e5d537bf624c50f216fdbf45eaea4e9311dd9d1b77f"
        },
        "input": {
          "git_blob": "2971ce8d7a7beb228c48ca1f45277df29df3f527",
          "bytes": 58340,
          "sha256": "ade8cc59c0b759cc3d000b33a834c875452864aec7bf580691b497be5e45e601"
        }
      },
      "author": "runtime_setup",
      "reviewer": "root",
      "distinct": true,
      "static": {
        "git_blob": "0a7d51a14d7ce9cd9f905302ad6accacb6731217",
        "bytes": 4410,
        "sha256": "b859c19e61f661e1f15c4202f38f6c8db035f029d0b9360414716856fa850214"
      },
      "comparisons": 41,
      "findings": [],
      "scope": "Whole inverse exact both directions. Source changes only EXPECTED_PLAN. All source/type/runtime/provider/partial gates literal. Exact six current documents, origin and full custody match Root evidence.",
      "execution": {
        "observer": 0,
        "adopter": 0,
        "native": 0,
        "source": 0,
        "type": 0
      }
    },
    "observer_entry": {
      "schema": "P196_ROOT_NATIVE43_OBSERVER_ENTRY_V1",
      "status": "ROOT_AUTHORIZED_ONE_EXACT_ORIGINAL_OBSERVER_CALL",
      "source": {
        "git_blob": "a84c80e0389099cfefaef1f4f00f31ade971f453",
        "bytes": 30537,
        "sha256": "e715d99c5b3aa8ef41af1ef94958b101c561a2f0a679e47c2a86307bde5313ad"
      },
      "plan": {
        "git_blob": "8091b194b3179bce46056ae2f1535b1df72f8921",
        "bytes": 1244445,
        "sha256": "958b8082ffdbdd5b0fd05e5d537bf624c50f216fdbf45eaea4e9311dd9d1b77f"
      },
      "input": {
        "git_blob": "2971ce8d7a7beb228c48ca1f45277df29df3f527",
        "bytes": 58340,
        "sha256": "ade8cc59c0b759cc3d000b33a834c875452864aec7bf580691b497be5e45e601"
      },
      "peer": {
        "git_blob": "a57b22282a900c4a3dd082e89fb73ad00c1bf977",
        "bytes": 1342,
        "sha256": "f50a13a1618fef689c555c0c2036f7de4e30deae56a4c92d8e9f7f1129b51a03"
      },
      "reader": {
        "git_blob": "afda494603e7ce9e6a852486a50cdb3b6dcf990e",
        "bytes": 2146,
        "sha256": "6ebd3f53cb02927b2a1c9e084a58ab09f5184f9266931e40431f52b508f75ddb"
      },
      "original_custody": {
        "git_blob": "9e0a64706fcb9868662217209c242907f1a50c17",
        "bytes": 3900,
        "sha256": "2808e4498d476d356442a63b71ae883e7cac62d31d34ce8af9a0ffc50890d4ed"
      },
      "physical_checkpoint": {
        "commit": "f40eab35dfac6141a0ab6a871ed45af3205a22ed",
        "tree": "d071c52d6c340007e8fc235f9c7e9b32c7ba9e7c",
        "parent": "1c7d26aba1cf4430747ce10f1d0b12d33e82dfe4",
        "paths": 249
      },
      "physical_readback": {
        "git_blob": "db8a1085994954c173b107c83c4622af30a2d107",
        "bytes": 48730,
        "sha256": "dace4eb837fc42fb196d08a7eb3e24dbc2bf1a5e5c343c95464a7194aa7bd161"
      },
      "automatic_retry": false,
      "original_log_requests_authorized": 0,
      "source_compiler_invocations_authorized": 0,
      "adopter_invocations_authorized": 0
    },
    "observer_receipt": {
      "schema": "P196_ROOT_NATIVE43_OBSERVER_RECEIPT_V1",
      "status": "CLOSED_ONE_ACTUAL_OBSERVER_SUCCESS",
      "source": {
        "git_blob": "a84c80e0389099cfefaef1f4f00f31ade971f453",
        "bytes": 30537,
        "sha256": "e715d99c5b3aa8ef41af1ef94958b101c561a2f0a679e47c2a86307bde5313ad"
      },
      "plan": {
        "git_blob": "8091b194b3179bce46056ae2f1535b1df72f8921",
        "bytes": 1244445,
        "sha256": "958b8082ffdbdd5b0fd05e5d537bf624c50f216fdbf45eaea4e9311dd9d1b77f"
      },
      "input": {
        "git_blob": "2971ce8d7a7beb228c48ca1f45277df29df3f527",
        "bytes": 58340,
        "sha256": "ade8cc59c0b759cc3d000b33a834c875452864aec7bf580691b497be5e45e601"
      },
      "peer": {
        "git_blob": "a57b22282a900c4a3dd082e89fb73ad00c1bf977",
        "bytes": 1342,
        "sha256": "f50a13a1618fef689c555c0c2036f7de4e30deae56a4c92d8e9f7f1129b51a03"
      },
      "entry": {
        "git_blob": "8bfaeda3cda2e5963ec3936aba5f84364a81641e",
        "bytes": 1770,
        "sha256": "c43b8ccffaad85fcb3cca1512c3c564c0a99e584958c06a795ed2ca05d7cc802"
      },
      "result": {
        "git_blob": "c1c14b0dddd1bc61c8270c0789abd85ef932d369",
        "bytes": 162319,
        "sha256": "b2da8b3a5bdac972dcee760b60a0808c12ebeafcc7b206806b1e3b3bc1c85a20"
      },
      "stage": {
        "commit": "783fc35185a044a013ca246524d1bd2014005d1b",
        "tree": "dbe889456fbc50a4b95cd116d9d30b486b546ed6",
        "parent": "a94cec94c961487ee7685616929a9ba5007ae2d7",
        "paths": 13,
        "attempt": 1
      },
      "stage_readback": {
        "git_blob": "6b3e8f76c6b9542a3048ec3ff96fcd765b2d6e77",
        "bytes": 2722,
        "sha256": "48d1108a6b0f048c5d1748065be6402b33996fc390f0b8ac3334bfae71086fd5"
      },
      "comparisons": 1454,
      "findings": [],
      "source_candidates": 7,
      "full_types": 19,
      "current_members": 114,
      "source_dispositions": [
        {
          "module": "P196.OriginalMotifScalarCoreUniformCuts",
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "module": "P196.OriginalMotifScalarPrefixStrip",
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "module": "P196.OriginalMotifScalarPrefixMinimal",
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "module": "P196.OriginalMotifScalarPrefixWordShift",
          "status": "SOURCE_REJECTED",
          "consumed": true
        },
        {
          "module": "P196.OriginalMotifScalarSingleStockDigits",
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "module": "P196.OriginalMotifDecimalWidth",
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "module": "P196.OriginalMotifScalarSingleStockCaps",
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "module": "P196.OriginalMotifScalarSelectedSignEdge",
          "status": "SOURCE_AND_TYPE_PASS_CANDIDATE",
          "consumed": true
        },
        {
          "module": "P196.OriginalMotifReturnedScalarCapPhase",
          "status": "EXPLICIT_UNINVOKED",
          "consumed": false
        }
      ],
      "reader": {
        "network_reads": 97,
        "unique_members": 97
      },
      "execution": {
        "observer": 1,
        "adopter": 0,
        "source": 0,
        "type": 0,
        "native": 0,
        "original_endpoint_requests": 0
      },
      "automatic_retry": false
    },
    "current_publication_entry": {
      "schema": "P196_ROOT_NATIVE43_PUBLISHER_ENTRY_V1",
      "status": "ROOT_ENTERING_REVIEWED_PUBLISHER_ONCE",
      "publisher": {
        "git_blob": "da797764afc65c515cbd0cfd365aaca0749137d6",
        "bytes": 5163,
        "sha256": "17a06bb0359e74d1ae473ce5c6fb6b7c65a24b23c6bf66493b32a5bbcd1b6159"
      },
      "entry": "activateFinite196Native43",
      "controller": {
        "git_blob": "67f5e99acd5317d7edef41e274bafe11582d9927",
        "bytes": 1302949,
        "sha256": "11f342cf409cee670fcb86240dd22756188eb5ad0e14457dfb70ac652fdb97ad"
      },
      "manifest": {
        "git_blob": "342de7517188d1db1ce2ddbd2a469d2962df06d6",
        "bytes": 258086,
        "sha256": "7ab17801c2ef8aac09152bc5a0adcdbd6abec322a79c45be6d8c2b66ca665aed"
      },
      "workflow": {
        "git_blob": "e1600fc0ce5a35491cc4fd360ce25528da05b805",
        "bytes": 3115,
        "sha256": "8a97dc7c6fd53b186e97827467fd692dd0109356ccfb840051e385445743a93e"
      },
      "peer": {
        "git_blob": "a322e8b491708d27801ae4ba92ed38be4cecdb9b",
        "bytes": 5545,
        "sha256": "eba39e56e2a4fd8219ed9764b90e9b3842c715ffa994b2eca012e3dcbf9e1510"
      },
      "release": {
        "git_blob": "3b41895471b3b6af7349a5fc160b2384083eab72",
        "bytes": 1549,
        "sha256": "6d32df021bc48e7e59bcc06d2adfb7182d11b88ce8e130633de8a9d4fe30c4d5"
      },
      "stage": {
        "commit": "08efb694dd4f5e0d1f9d2fbb5395f6abccb72696",
        "tree": "b4aa57c0265f085f464c457d550cf60e7442612f",
        "parent": "f9bda9f704b9a7228b99e70632634388b5b0b554",
        "paths": 20,
        "attempt": 1
      },
      "stage_readback": {
        "git_blob": "c4f9b491a6d8d1cc0da5f0888e13350c9fec3362",
        "bytes": 3892,
        "sha256": "831ff95d1c731e1cbd3a29d6907a9f5482e61d8ce435af9f361bcd17dd2fce83"
      },
      "actual_complete_data_gate": {
        "git_blob": "263c83acb6b2edebaedd5ce161d80119ad072ea6",
        "bytes": 5037,
        "sha256": "2370db1a9a37e9118c04ccc3e29d1ffa4ab2ff708aaaeef2681df749631ada77"
      },
      "automatic_retry": false
    },
    "current_publication_result": {
      "parent": "5403fcf3706a0b57c2995f4b9865666f4ef2c50b",
      "commit": "a8194049c0770367327d02ff1a889342be784c0e",
      "activation": {
        "git_blob": "444d61dcceda0e57793edfc203f20c4484098512",
        "bytes": 1248,
        "sha256": "fc1ae9aee0942454bb72273c1ab9693a817c2a1958b00f96617f5f4765df9afc"
      },
      "checks": 6,
      "ref": {
        "success": true
      }
    },
    "current_release": {
      "status": "ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH",
      "controller": {
        "git_blob": "67f5e99acd5317d7edef41e274bafe11582d9927",
        "bytes": 1302949,
        "sha256": "11f342cf409cee670fcb86240dd22756188eb5ad0e14457dfb70ac652fdb97ad"
      },
      "manifest": {
        "git_blob": "342de7517188d1db1ce2ddbd2a469d2962df06d6",
        "bytes": 258086,
        "sha256": "7ab17801c2ef8aac09152bc5a0adcdbd6abec322a79c45be6d8c2b66ca665aed"
      },
      "workflow": {
        "git_blob": "e1600fc0ce5a35491cc4fd360ce25528da05b805",
        "bytes": 3115,
        "sha256": "8a97dc7c6fd53b186e97827467fd692dd0109356ccfb840051e385445743a93e"
      },
      "peer": {
        "git_blob": "a322e8b491708d27801ae4ba92ed38be4cecdb9b",
        "bytes": 5545,
        "sha256": "eba39e56e2a4fd8219ed9764b90e9b3842c715ffa994b2eca012e3dcbf9e1510"
      },
      "actual_complete_data_gate": {
        "git_blob": "263c83acb6b2edebaedd5ce161d80119ad072ea6",
        "bytes": 5037,
        "sha256": "2370db1a9a37e9118c04ccc3e29d1ffa4ab2ff708aaaeef2681df749631ada77"
      },
      "prior_closed_data_gate_failures": [
        {
          "git_blob": "9a2d4c0e13c5aad8c7050779442de2cf64fb105a",
          "bytes": 4303,
          "sha256": "1a012974afceef20fe1fe4dd4c2599be1de40813f3be3b35432e61733ad130b7"
        },
        {
          "git_blob": "7ba1a5bc7eae99f64fe86a4175dd90e9ae2c9843",
          "bytes": 4421,
          "sha256": "827185f2b3bb7ce800031f22a3bc130c2bc8e7819f60935daffdf642a3108771"
        }
      ],
      "source_compiler_invocations_authorized": 9,
      "full_public_types": 23,
      "prior_provider_recompilations_authorized": 0,
      "automatic_retry_allowed": false
    },
    "current_control_peer": {
      "schema": "P196_ROOT_NATIVE43_DISTINCT_CONTROL_PEER_V1",
      "status": "CLOSED_COMPACT_FINITE196_NATIVE43_CONTROL",
      "subject": {
        "controller": {
          "git_blob": "67f5e99acd5317d7edef41e274bafe11582d9927",
          "bytes": 1302949,
          "sha256": "11f342cf409cee670fcb86240dd22756188eb5ad0e14457dfb70ac652fdb97ad"
        },
        "manifest": {
          "git_blob": "342de7517188d1db1ce2ddbd2a469d2962df06d6",
          "bytes": 258086,
          "sha256": "7ab17801c2ef8aac09152bc5a0adcdbd6abec322a79c45be6d8c2b66ca665aed"
        },
        "workflow": {
          "git_blob": "e1600fc0ce5a35491cc4fd360ce25528da05b805",
          "bytes": 3115,
          "sha256": "8a97dc7c6fd53b186e97827467fd692dd0109356ccfb840051e385445743a93e"
        },
        "publisher": {
          "git_blob": "da797764afc65c515cbd0cfd365aaca0749137d6",
          "bytes": 5163,
          "sha256": "17a06bb0359e74d1ae473ce5c6fb6b7c65a24b23c6bf66493b32a5bbcd1b6159"
        }
      },
      "findings": [],
      "comparisons": 2159,
      "whole_document_count": 95,
      "whole_document_bytes": 9176170,
      "checker": {
        "git_blob": "e4d77da75ca8bfadab08caaed60ca6f7876a1b00",
        "bytes": 19723,
        "sha256": "ca18236fea00a7bc841227b8576eb0990fc71e99158b38e756617756de934de8"
      },
      "input_map": {
        "git_blob": "1984a276cec0d4cad97e373e0bd6b8b05a8e1526",
        "bytes": 19288,
        "sha256": "27c83e0b9a62df231f9f5af47ebbbc54530ce0cfbc22474c52a05e0fdc39093d"
      },
      "checks": {
        "git_blob": "68a07aa406278c46b876fece44b3176043d57078",
        "bytes": 211860,
        "sha256": "382cc2914b16938571ced24d41d0647713550753444de8d8a96efeb5f63b8c7c"
      },
      "exact_report_reproduced": true,
      "bounded_caller_peer": {
        "git_blob": "fc5e6d8adf8da7c05ff7d0f938757f6e3f489808",
        "bytes": 16493,
        "sha256": "b4509b39e318a822dc6ca4873bfab9db3e9a9ecae8052a027e448f22a339053a"
      },
      "authority_peer": {
        "git_blob": "df9284e1b310e1003012695a30043f8dea00e64e",
        "bytes": 2341,
        "sha256": "512d57811d8ac5aac4085ef402d27a7408f67c262dbbbf182d14cda958edc7e5"
      },
      "audit_alias_peers": [
        {
          "git_blob": "f19bb6ffa808aff79121c3e0ad8701ed1a0c52d4",
          "bytes": 1432,
          "sha256": "915f80a3109ed69bae3e91d83404e810843a4bc01a919af333c139541260cb2c"
        },
        {
          "git_blob": "ec6e7e1f4e892b3237a2428cd5d2c23fd7758521",
          "bytes": 1608,
          "sha256": "5f40d5304287d4fefb3b39ea2d32e3ebc5faa4e866a4713cec74318411d9a5e1"
        }
      ],
      "root_whole_inverse_checks": [
        {
          "label": "workflow route",
          "passed": true
        },
        {
          "label": "checkpoint route",
          "passed": true
        },
        {
          "label": "execution workflow route",
          "passed": true
        },
        {
          "label": "execution checkpoint route",
          "passed": true
        },
        {
          "label": "exact fresh manifest pin",
          "passed": true
        },
        {
          "label": "exact actual214 and nine target counts",
          "passed": true
        },
        {
          "label": "current1163 exclusions",
          "passed": true
        },
        {
          "label": "output directory",
          "passed": true
        },
        {
          "label": "input cache directory",
          "passed": true
        },
        {
          "label": "immutable publication user agent",
          "passed": true
        },
        {
          "label": "activation protocol namespace",
          "passed": true
        },
        {
          "label": "fresh proof manifest schema",
          "passed": true
        },
        {
          "label": "preload literal proof manifest used by execution42",
          "passed": true
        },
        {
          "label": "freeze exact historical selection and add actual214 authority",
          "passed": true
        },
        {
          "label": "copied authority origin label",
          "passed": true
        },
        {
          "label": "fresh output namespace in main",
          "passed": true
        },
        {
          "label": "fresh immutable evidence namespace",
          "passed": true
        },
        {
          "label": "Whole exact forward controller",
          "passed": true
        },
        {
          "label": "Whole exact inverse controller",
          "passed": true
        },
        {
          "label": "Gate catalogue exact unique cardinality",
          "passed": true
        },
        {
          "label": "Gate catalogue exact bytes",
          "passed": true
        },
        {
          "label": "Authority block literal",
          "passed": true
        },
        {
          "label": "Expected exact nine source and driver totals",
          "passed": true
        },
        {
          "label": "Expected exact 23 types and audits",
          "passed": true
        },
        {
          "label": "No native43 gate execution yet",
          "passed": true
        }
      ],
      "execution": {
        "native_invocations": 0,
        "controller_invocations": 0,
        "source_compiler_invocations": 0,
        "type_compiler_invocations": 0,
        "observer_invocations": 0,
        "adopter_invocations": 0,
        "Python_predicate_evaluations": 0,
        "original_endpoint_requests": 0,
        "ref_mutations": 0
      },
      "remaining_gate": "Root-owned complete CPython data predicate evaluation, before source/native activation.",
      "authorship": {
        "control_author": "runtime_setup",
        "reviewer": "root",
        "distinct": true
      },
      "prior_static_review": {
        "git_blob": "361e91f1f1ebc33b0e481f7cdc4135f13edeab30",
        "bytes": 5026,
        "sha256": "8767a571f696ac77056e720317e3c5c3b1fd16160293673039a678a5ac3c50b8"
      },
      "actual_complete_data_gate": {
        "git_blob": "263c83acb6b2edebaedd5ce161d80119ad072ea6",
        "bytes": 5037,
        "sha256": "2370db1a9a37e9118c04ccc3e29d1ffa4ab2ff708aaaeef2681df749631ada77"
      },
      "qualification": "Distinct Root control review closed by exact complete Python data validation; native Lean compiler result remains pending."
    },
    "current_validation_receipt": {
      "schema": "P196_ROOT_NATIVE43_COMPLETE_GATE_SUCCESS_RECEIPT_V1",
      "status": "CLOSED_ACTUAL_COMPLETE_PINNED_DATA_VALIDATION",
      "origin": {
        "run": 53302293439,
        "job": 165070624400,
        "head": "a6319f4530d21892f5deee953473b31f4ef7e07f",
        "attempt": 1,
        "run_number": 1
      },
      "entry": {
        "git_blob": "49055f521d8cc62d8049eef7390a51ff67ef98dc",
        "bytes": 4156,
        "sha256": "409567d9656be6e7e4e9208fd01f4753986e9b30ce44455de13b7bded31b019a"
      },
      "activation": {
        "git_blob": "e67842b5e2cb7e60c34b3d6851dc0cfd5a7692e7",
        "bytes": 928,
        "sha256": "f76348e78fc870d4c7c1d38ee5147fc802cd3b90bafa094205d64a3d0e91682c"
      },
      "stage": {
        "commit": "af05aefb2af4e8eeb01d9fd42cafd6c489566519",
        "tree": "4d6d9c8702b590ba37921a7774eb68cf7bb97733",
        "parent": "67d0480b2e6d4ac04feb0969ff0de96a5aa55724",
        "paths": 89,
        "attempt": 1
      },
      "stage_readback": {
        "git_blob": "71caf87936d6cb8aa98acb1e44ff05cab4648698",
        "bytes": 17806,
        "sha256": "94dc4ed844e8ec985ca9276870b435739f66f8b49001d09d48ec8fb81a84ceb9"
      },
      "checker": {
        "git_blob": "424020fe9660fabdc394caa1816be8aa7ae6da83",
        "bytes": 26859,
        "sha256": "6dd12690608a662f36798c908f1f07d930f9dfca163c14be5861124d74740140"
      },
      "workflow": {
        "git_blob": "85fd0421ce4b7aea93db03bf6d230c5a3c290608",
        "bytes": 7247,
        "sha256": "0c81cb226be2f87d1281f0c07756f4a95ef79f45371a32b5ba077f60d2dade56"
      },
      "input": {
        "git_blob": "21d5652b90b4e7709ccfc61455e7d7d38bda32aa",
        "bytes": 145965,
        "sha256": "c1d8130223707114a8b5ec41e0c4574a37bc68113a7b377b19e9b943439de60c"
      },
      "controller": {
        "git_blob": "67f5e99acd5317d7edef41e274bafe11582d9927",
        "bytes": 1302949,
        "sha256": "11f342cf409cee670fcb86240dd22756188eb5ad0e14457dfb70ac652fdb97ad"
      },
      "manifest": {
        "git_blob": "342de7517188d1db1ce2ddbd2a469d2962df06d6",
        "bytes": 258086,
        "sha256": "7ab17801c2ef8aac09152bc5a0adcdbd6abec322a79c45be6d8c2b66ca665aed"
      },
      "original_log_entry": {
        "git_blob": "eef2ce11b022d1b20d7e622f800a5b9832ea28ee",
        "bytes": 269,
        "sha256": "1efafe03d87b0c0d0e3df6ab08631d938f9e8ef9334c817e9f571b6168b40c6e"
      },
      "original_log": {
        "git_blob": "ffdb849fd6a37673c8b56c352ba5fa36d7256496",
        "bytes": 13541,
        "sha256": "22a32b924cf3b278ef24362f9cef6f94160db38bb5ba278005f5c0a02e24ea87"
      },
      "original_envelope": {
        "git_blob": "529e0c0dcccf172190f66197d6c41adfc49b09af",
        "bytes": 1585,
        "sha256": "e09cf458dece372d636ebaa94b1f3542ce15f06aba4bf775eaa8fcc662154b3f"
      },
      "result": {
        "git_blob": "e69bb583c6d7b84035ca5af1ef84ebf5574e72d3",
        "bytes": 948627,
        "sha256": "c29342d3e3d05c1ff1ecc5fa9ca4010570d809c5d34cd8e3966107fabd9cc02d"
      },
      "stdout": {
        "git_blob": "0ba4a683c318bd4feb63ba1e4604acaecb36d2b9",
        "bytes": 236,
        "sha256": "5e4dadd84a38850081171c276ebff905d1c32eb41800242ac8a74bed75ec5810"
      },
      "stderr": {
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "run_record": {
        "git_blob": "3e0ea2e9d018e299347881486067f4d6ce41a6c5",
        "bytes": 13856,
        "sha256": "31582a098f0bccc3d7f199201323fd5b9b912c122b311df64cb24a708295f2fa"
      },
      "jobs_record": {
        "git_blob": "29b63d680e9163a6dfb73f01062cb7355f153b7a",
        "bytes": 1995,
        "sha256": "0bdc1a16d89ad6a762fc941876ed5ff4f2177854aa14d684f2f2143a626944e4"
      },
      "actual": {
        "documents": 486,
        "document_bytes": 65971800,
        "selected_functions": 10,
        "require_evaluations": 5735,
        "require_by_function": {
          "check": 1000,
          "get_blob": 1476,
          "validate_inputs": 3259
        },
        "validate_inputs_sites": 1794,
        "unvisited_sites": 0,
        "cache_misses": 0,
        "index_AST_controls": 16,
        "findings": [],
        "counts": {
          "copied_object_bytes": 123699920,
          "copied_providers": 214,
          "driver_bytes": 20137,
          "drivers": 9,
          "new_sources": 9,
          "ordered_audits": 23,
          "public_types": 23,
          "source_bytes": 98758
        },
        "consumed_count": 1163
      },
      "execution": {
        "data_only_checker_invocations": 1,
        "extracted_validate_inputs_invocations": 1,
        "whole_controller_module_execution": 0,
        "controller_main_invocations": 0,
        "runtime_installs": 0,
        "provider_restores": 0,
        "source_compiler_invocations": 0,
        "imported_type_compiler_invocations": 0,
        "original_endpoint_requests": 0,
        "observer_invocations": 0,
        "adopter_invocations": 0,
        "publisher_invocations": 0
      },
      "source_consumption_added": 0,
      "prior_closed_failures": [
        {
          "git_blob": "9a2d4c0e13c5aad8c7050779442de2cf64fb105a",
          "bytes": 4303,
          "sha256": "1a012974afceef20fe1fe4dd4c2599be1de40813f3be3b35432e61733ad130b7"
        },
        {
          "git_blob": "7ba1a5bc7eae99f64fe86a4175dd90e9ae2c9843",
          "bytes": 4421,
          "sha256": "827185f2b3bb7ce800031f22a3bc130c2bc8e7819f60935daffdf642a3108771"
        }
      ],
      "route_closed": true,
      "automatic_retry": false
    },
    "original_log_entry": {
      "schema": "P196_ROOT_ORIGINAL_LOG_ENTRY_V1",
      "repo": "taco-jpg/p196-algorithm",
      "run": 53302757950,
      "job": 165072091656,
      "head": "a8194049c0770367327d02ff1a889342be784c0e",
      "attempt": 1,
      "run_number": 1,
      "invocations": 1,
      "automatic_retry": false
    }
  },
  "companion_role_paths": {
    "custody": "research/checkpoints/494839-finite196-native43/observer-bound/CUSTODY.json",
    "member_readback": "research/checkpoints/494839-finite196-native43/observer-bound/MEMBER_READBACK.json",
    "observer_peer": "research/checkpoints/494839-finite196-native43/observer-bound/ROOT_PEER.json",
    "observer_entry": "research/checkpoints/494839-finite196-native43/observer-bound/ROOT_ENTRY.json",
    "observation": "research/checkpoints/494839-finite196-native43/observer-bound/OBSERVATION.json",
    "observer_receipt": "research/checkpoints/494839-finite196-native43/observer-bound/RECEIPT.json",
    "observer_source": "research/checkpoints/494839-finite196-native43/observer-bound/OBSERVER.js",
    "plan": "research/checkpoints/494839-finite196-native43/observer-bound/PLAN.json",
    "observer_interface": "research/checkpoints/494839-finite196-native43/observer-bound/INTERFACE.json",
    "observer_input": "research/checkpoints/494839-finite196-native43/observer-bound/INPUT.json"
  }
};

function inspectNative43AdopterMetadata(input,B,H){
 const audit=[],values={},D=input.documents;
 const require=(ok,label)=>{audit.push({name:label,pass:!!ok});if(!ok)throw Error("Native43 metadata: "+label);},exact=(a,b,label)=>require(H.equal(a,b),label);
 const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const read=(w,label,pin)=>{require(w&&typeof w.raw==="string"&&pinOK(w.pin),label+" wrapper");exact(H.textPin(w.raw),w.pin,label+" bytes");if(pin)exact(w.pin,pin,label+" pin");return JSON.parse(w.raw);};
 exact(input.schema,"P196_FINITE196_NATIVE43_ADOPTION_BUILDER_INPUT_V1","input schema");
 exact(Object.keys(D).sort(),Object.keys(B.document_pins).sort(),"current document roles");
 for(const[k,p]of Object.entries(B.document_pins)){if(k==="current_publisher_source"){require(typeof D[k].raw==="string","whole publisher");exact([H.textPin(D[k].raw),D[k].pin],[p,p],"publisher identity");}else values[k]=read(D[k],k,p);}
 for(const[k,r]of Object.entries(B.records))exact(values[k],r,"whole immutable metadata "+k);
 const plan=values.plan,prior=values.prior_providers,ledger=values.prior_consumption,priorAdoption=values.prior_adoption,ratification42=values.prior_ratification;
 const priorEntry=values.prior_adopter_entry,priorReceipt=values.prior_adopter_receipt,priorResult=values.prior_adopter_result,priorPeer=values.prior_adopter_peer,priorPostcheck=values.prior_adopter_postcheck;
 exact([prior.schema,prior.status],["P196_ACTUAL214_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE42_PARTITION_ADOPTED"],"actual214 schema");
 exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[214,214,123699920],"actual214 counts");
 exact([prior.adoption,prior.current1163],[D.prior_adoption.pin,D.prior_consumption.pin],"actual214 documents");
 exact([priorAdoption.schema,priorAdoption.status],["P196_FINITE196_NATIVE42_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE42_PARTITION"],"prior42 complete");
 exact([ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1163,1163,1163],"unique current1163");
 exact([ratification42.schema,ratification42.status],["P196_ROOT_ACTUAL214_AUTHORITY_RATIFICATION_V1","ROOT_RATIFIED_ACTUAL42_THREE_SOURCE_AND_TYPE_ADMISSIONS_ON_LITERAL211"],"actual214 ratification");
 exact([ratification42.providers,ratification42.current,ratification42.adoption],[D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin],"ratified outputs");
 exact([ratification42.actual_adopter_result,ratification42.actual_adopter_receipt,ratification42.root_postcheck],[D.prior_adopter_result.pin,D.prior_adopter_receipt.pin,D.prior_adopter_postcheck.pin],"ratified actual42 chain");
 exact([ratification42.first211_complete_rows_literal,ratification42.recompilation_of_admitted_sources_authorized],[true,false],"literal211 no replay");
 exact(ratification42.global_status,{original196:"OPEN",unrestricted_all_N_DFA:"OPEN"},"no global promotion");
 exact([priorEntry.schema,priorEntry.status],["P196_ROOT_NATIVE42_ADOPTER_ENTRY_V1","SOLE_ACTUAL_DATA_ONLY_ADOPTER_ENTRY_AUTHORIZED"],"prior actual entry");
 exact([priorEntry.source,priorEntry.bindings,priorEntry.input_map,priorEntry.peer],[B.historical_native42_source,B.historical_native42_bindings,D.historical_native42_input_map.pin,D.prior_adopter_peer.pin],"prior reviewed entry");
 exact([priorEntry.prior_current_adopter_invocations,priorEntry.separate_validation_invocations,priorEntry.old_adopter_reentries,priorEntry.source_compiler_invocations,priorEntry.original_endpoint_requests,priorEntry.automatic_reentry_allowed],[0,0,0,0,0,false],"prior entry counters");
 exact([priorReceipt.schema,priorReceipt.status],["P196_ROOT_NATIVE42_ACTUAL_ADOPTER_RECEIPT_V1","ACTUAL_DATA_ONLY_ADOPTER_ONCE_COMPLETED"],"prior actual completion");
 exact([priorReceipt.source,priorReceipt.bindings,priorReceipt.input_map,priorReceipt.peer,priorReceipt.actual_entry,priorReceipt.actual_result,priorReceipt.postcheck],[B.historical_native42_source,B.historical_native42_bindings,D.historical_native42_input_map.pin,D.prior_adopter_peer.pin,D.prior_adopter_entry.pin,D.prior_adopter_result.pin,D.prior_adopter_postcheck.pin],"prior complete receipt chain");
 exact(priorReceipt.derived,{adoption:D.prior_adoption.pin,current:D.prior_consumption.pin,providers:D.prior_providers.pin},"prior exact outputs");
 exact([priorReceipt.actual_invocations,priorReceipt.original_endpoint_requests,priorReceipt.native_invocations,priorReceipt.old_adopter_reentry],[1,0,0,0],"prior actual counters");
 exact([priorResult.schema,priorResult.status,priorResult.complete_batch],["P196_FINITE196_NATIVE42_ADOPTION_BUILDER_RESULT_V1","DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",true],"prior result completion");
 exact(priorResult.execution,{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},"prior data-only scope");
 exact([priorResult.counts,ratification42.counts,priorPostcheck.counts],[priorReceipt.counts,priorReceipt.counts,priorReceipt.counts],"prior whole dimensions");
 for(const[n,k,v]of [["providers","prior_providers",prior],["current","prior_consumption",ledger],["adoption","prior_adoption",priorAdoption]]){exact(read(priorResult.documents[n],"prior actual "+n,D[k].pin),v,"prior whole output "+n);exact(priorResult.documents[n].raw,D[k].raw,"prior output serialization "+n);}
 exact([priorPeer.source,priorPeer.bindings,priorPeer.input_map,priorPeer.findings],[B.historical_native42_source,B.historical_native42_bindings,D.historical_native42_input_map.pin,[]],"prior distinct subject");
 exact([priorPostcheck.schema,priorPostcheck.source,priorPostcheck.result,priorPostcheck.comparisons,priorPostcheck.findings],["P196_ROOT_NATIVE42_ADOPTER_POSTCHECK_V1",B.historical_native42_source,D.prior_adopter_result.pin,28,[]],"prior actual postcheck");
 require(priorPostcheck.checks.length===28&&priorPostcheck.checks.every(r=>r.pass===true),"all prior postchecks passed");
 exact([plan.baseline.actual214,plan.baseline.current1163,plan.baseline.native42_adoption,plan.baseline.native42_ratification],[D.prior_providers.pin,D.prior_consumption.pin,D.prior_adoption.pin,D.prior_ratification.pin],"original43 authority");
 exact(plan.prior_actual_authority.native42_actual_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin},"plan actual214");
 exact(plan.prior_actual_authority.native42_ratification,ratification42,"whole actual214 ratification");
 exact(plan.prior_actual_authority.source_and_type_admissions,priorAdoption.source_and_type_admissions,"prior exact source/type rows");
 exact(plan.prior_actual_authority.native42_original_execution_authority,priorAdoption.original_execution_authority,"prior original211 runtime");
 exact([plan.expected_restore.providers.length,plan.expected_restore.object_bytes],[214,123699920],"original214 restore");
 exact(plan.counts,B.expected_counts,"fixed nine-source counts");
 exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy214 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"actual43 origin");
 exact(plan.concurrent_held_union_policy.original_provider_table,D.prior_providers.pin,"frozen provider table");
 exact([plan.concurrent_held_union_policy.observer_rebase_allowed,plan.concurrent_held_union_policy.later_data_union_requires_exact_ratified_authority],[false,true],"no observer rebase");
 const obs=values.observation,observedInput=values.observer_input,rawReadback=values.member_readback,physicalReadback=values.physical_stage_readback,companionReadback=values.companion_stage_readback;
 require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"actual observer input");
 const refs={},native={};for(const n of ["run","jobs","result","inventory","activation","custody"]){native[n]=read(observedInput.documents[n],"original "+n);refs[n]=observedInput.documents[n].pin;}
 exact(Object.keys(observedInput.documents).sort(),["activation","custody","inventory","jobs","result","run"],"six original roles");
 exact(obs.schema,"P196_FINITE196_NATIVE43_OBSERVATION_V1","observation schema");
 require(["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","VERIFIED_INCOMPLETE_NATIVE_OUTPUT","VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"].includes(obs.status),"verified observation status");
 exact(obs.findings,[],"actual observation findings");require(obs.checks.length>0&&obs.checks.every(r=>r.pass===true)&&obs.comparisons===obs.checks.length,"all actual observer predicates");
 exact(obs.plan,B.plan,"actual exact plan");exact(obs.documents,refs,"all observed document pins");
 exact([obs.run_id,obs.job_id,obs.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"actual observation origin");
 exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"actual observer no replay");
 exact([native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"],"terminal original run");
 require(native.jobs.jobs.length===1,"sole original job");exact([native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"],"terminal original job");
 exact(native.activation,plan.original_activation,"whole published activation");exact(refs.activation,plan.frozen.activation,"published activation bytes");
 const inv=native.inventory,custody=native.custody;
 exact([native.result.schema,native.result.run_id,native.result.head],["P196_FINITE196_NATIVE43_RESULT_V1",B.origin.run_id,B.origin.head],"result origin");exact(native.result.inventory,refs.inventory,"result inventory");
 exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE43_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"current original inventory");
 require(inv.files.length===inv.file_count,"complete inventory");exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"actual observer all members");
 exact(refs.custody,B.actual_evidence.custody,"raw custody identity");exact(custody,B.current_custody_record,"whole actual custody");
 exact([custody.schema,custody.status],["P196_ROOT_NATIVE43_ORIGINAL_CUSTODY_V1","COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING"],"truthful pre-observation custody");
 exact(custody.origin,B.origin,"complete original custody origin");for(const k of ["run","jobs","result","inventory"])exact(custody[k],refs[k],"direct custody "+k);
 exact([custody.activation_published,custody.activation_values_equal],[refs.activation,true],"published activation equality");
 exact(custody.activation_saved,inv.files.find(r=>r.path==="ACTIVATE.json").pin,"saved activation exact member");require(!H.equal(custody.activation_saved,refs.activation),"distinct serializations retained");
 exact([custody.member_readback,custody.physical_readback],[D.member_readback.pin,D.physical_stage_readback.pin],"whole current custody chain");
 exact(custody.physical_checkpoint,{commit:B.actual_physical_checkpoint.commit,tree:B.actual_physical_checkpoint.tree,parent:B.actual_physical_checkpoint.parent,prefix:plan.checkpoint_root+"/original"},"actual physical custody");
 exact([custody.raw_tree,custody.current_members,custody.current_bytes,custody.findings],[inv.raw_tree,inv.file_count,inv.total_bytes,[]],"whole custody cardinality");
 exact([custody.source_compiler_invocations,custody.imported_type_compiler_invocations,custody.prior_provider_compiler_invocations],[8,7,0],"actual native entries");
 exact([custody.source_and_full_type_passes,custody.public_types_passed,custody.rejected_source_count,custody.uninvoked_source_count,custody.admissions_claimed],[7,19,1,1,0],"pre-adoption custody partition");
 exact(custody.current_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin,providers_count:214,current_source_exclusions:1163,total_object_bytes:123699920,status:"ACTUAL_ROOT_RATIFIED"},"custody exact prior214");
 exact([rawReadback.schema,rawReadback.status],["P196_NATIVE43_WHOLE_ORIGINAL_MEMBER_READBACK_V1","ALL114_WHOLE_BODIES_MATCH"],"whole114 readback");
 exact([rawReadback.origin,rawReadback.inventory],[{run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head},refs.inventory],"readback origin");
 exact([rawReadback.physical_checkpoint,rawReadback.physical_prefix],[B.actual_evidence.physical_commit,plan.checkpoint_root+"/original"],"readback physical origin");
 exact([rawReadback.files,rawReadback.unique_blobs,rawReadback.total_bytes,rawReadback.UTF8_files,rawReadback.UTF8_unique_blobs,rawReadback.binary_files,rawReadback.binary_bytes,rawReadback.original_log_requests,rawReadback.findings],[inv.file_count,inv.unique_blob_count,inv.total_bytes,100,83,14,4071184,1,[]],"whole114 counts");
 require(rawReadback.rows.length===inv.file_count,"all readback rows");
 for(const row of rawReadback.rows){const binary=row.path.endsWith(".olean");exact([row.whole_read,row.commit,row.kind,row.encoding],[true,B.actual_evidence.physical_commit,binary?"binary":"UTF8",binary?"strict_base64":"UTF8"],"whole strict readback "+row.path);exact(row.pin,inv.files.find(r=>r.path===row.path)?.pin,"exact member readback "+row.path);}
 const binaryRows=rawReadback.rows.filter(r=>r.path.endsWith(".olean"));exact([binaryRows.length,binaryRows.reduce((n,r)=>n+r.pin.bytes,0)],[14,4071184],"all14 binaries");
 const rb={...rawReadback,members:rawReadback.rows.map(r=>({path:r.path,pin:r.pin,matched:r.whole_read===true}))};
 const physicalPaths=new Map(),companionPaths=new Map(),preEntryPaths=new Map();
 for(const[record,bound,paths,label]of [[physicalReadback,B.actual_physical_checkpoint,physicalPaths,"original"],[values.pre_entry_companion_readback,B.pre_entry_companion_checkpoint,preEntryPaths,"entry"],[companionReadback,B.actual_companion_checkpoint,companionPaths,"companion"]]){
  exact([record.schema,record.status,record.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"complete "+label+" placement");
  exact([record.commit,record.tree,record.parent,record.paths],[bound.commit,bound.tree,bound.parent,bound.paths],"exact "+label+" checkpoint");
  require(record.checks.length===record.paths,"all "+label+" paths");
  for(const row of record.checks){require(typeof row.path==="string"&&!paths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched "+label+" path");paths.set(row.path,row.sha);}
 }
 const rawPrefix=plan.checkpoint_root+"/original/",metadataPrefix=plan.checkpoint_root+"/";
 exact([rawPrefix,metadataPrefix],[B.actual_member_prefix,B.actual_metadata_prefix],"original prefixes");
 for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"original physical member "+row.path);
 exact([...physicalPaths.keys()].filter(p=>p.startsWith(rawPrefix)).sort(),inv.files.map(r=>rawPrefix+r.path).sort(),"exact114 original subtree");
 const rawTree=values.raw_tree_metadata;exact([rawTree.sha,rawTree.truncated],[inv.raw_tree,false],"complete original tree");
 exact(rawTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0])),inv.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole tree equals inventory");
 const originalCompanions={
  [metadataPrefix+"RUN.json"]:refs.run,[metadataPrefix+"JOBS.json"]:refs.jobs,
  [metadataPrefix+"RESULT.json"]:refs.result,[metadataPrefix+"INVENTORY.json"]:refs.inventory,
  [metadataPrefix+"ORIGINAL_LOG.txt"]:custody.original_log,[metadataPrefix+"LOG_ENTRY.json"]:D.original_log_entry.pin,
  [metadataPrefix+"PUBLISHER_ENTRY.json"]:D.current_publication_entry.pin,[metadataPrefix+"PUBLISHER_RESULT.json"]:D.current_publication_result.pin,
  [metadataPrefix+"RAW_TREE.json"]:D.raw_tree_metadata.pin
 };
 for(const[path,pin]of Object.entries(originalCompanions)){require(pinOK(pin),"complete original companion pin");exact(physicalPaths.get(path),pin.git_blob,"physical original metadata "+path);}
 const companionRoles={custody:refs.custody,member_readback:D.member_readback.pin,observer_peer:B.observer_peer,observer_entry:D.observer_entry.pin,observation:D.observation.pin,observer_receipt:D.observer_receipt.pin,observer_source:B.observer,plan:B.plan,observer_interface:B.observer_interface,observer_input:D.observer_input.pin};
 exact(Object.keys(B.companion_role_paths).sort(),Object.keys(companionRoles).sort(),"all current observer companion roles");
 for(const[role,pin]of Object.entries(companionRoles)){const path=B.companion_role_paths[role];require(path.startsWith(metadataPrefix+"observer-bound/"),"same bound observer namespace");exact(companionPaths.get(path),pin.git_blob,"complete physical companion "+role);}
 exact(B.actual_companion_checkpoint.parent,B.pre_entry_companion_checkpoint.commit,"additive observer result child of entry stage");
 for(const [path,sha]of preEntryPaths)exact(companionPaths.get(path),sha,"all prior entry-stage files retained "+path);
 const logEntry=values.original_log_entry;
 exact([logEntry.schema,logEntry.repo,logEntry.run,logEntry.job,logEntry.head,logEntry.attempt,logEntry.run_number,logEntry.invocations,logEntry.automatic_retry],["P196_ROOT_ORIGINAL_LOG_ENTRY_V1",plan.repository,B.origin.run_id,B.origin.job_id,B.origin.head,1,1,1,false],"actual sole original log entry");
 exact([custody.log_entry,custody.original_log,custody.original_log_requests],[D.original_log_entry.pin,B.actual_evidence.original_log,1],"original log pin and single request");
 const observerReceipt=values.observer_receipt,observerEntry=values.observer_entry,observerPeer=values.observer_peer;
 exact([observerReceipt.schema,observerReceipt.status,observerReceipt.findings],["P196_ROOT_NATIVE43_OBSERVER_RECEIPT_V1","CLOSED_ONE_ACTUAL_OBSERVER_SUCCESS",[]],"compact actual observer receipt");
 exact([observerReceipt.entry,observerReceipt.result,observerReceipt.source,observerReceipt.plan,observerReceipt.input,observerReceipt.peer],[D.observer_entry.pin,D.observation.pin,B.observer,B.plan,D.observer_input.pin,B.observer_peer],"actual observer exact full chain");
 exact(observerReceipt.execution,{observer:1,adopter:0,source:0,type:0,native:0,original_endpoint_requests:0},"one current observer without replay");
 exact(observerReceipt.reader,{network_reads:97,unique_members:97},"actual immutable-member reader accounting");
 exact([observerReceipt.comparisons,observerReceipt.source_candidates,observerReceipt.full_types,observerReceipt.current_members],[obs.comparisons,obs.admitted_source_count,obs.admitted_full_types,obs.current_member_count],"actual receipt result dimensions");
 exact(observerReceipt.source_dispositions,obs.source_dispositions.map(({module,status,consumed})=>({module,status,consumed})),"complete actual mixed disposition receipt");
 exact([observerEntry.schema,observerEntry.status],["P196_ROOT_NATIVE43_OBSERVER_ENTRY_V1","ROOT_AUTHORIZED_ONE_EXACT_ORIGINAL_OBSERVER_CALL"],"sole actual observer entry");
 exact([observerEntry.source,observerEntry.plan,observerEntry.input,observerEntry.peer,observerEntry.original_custody],[B.observer,B.plan,D.observer_input.pin,B.observer_peer,refs.custody],"entry exact subject/custody");
 exact([observerEntry.physical_checkpoint,observerEntry.physical_readback],[B.actual_physical_checkpoint,D.physical_stage_readback.pin],"entry actual physical bytes");
 exact([observerEntry.automatic_retry,observerEntry.original_log_requests_authorized,observerEntry.source_compiler_invocations_authorized,observerEntry.adopter_invocations_authorized],[false,0,0,0],"entry isolated observation");
 exact([observerPeer.schema,observerPeer.status,observerPeer.findings],["P196_ROOT_NATIVE43_BOUND_OBSERVER_DISTINCT_PEER_V1","CLOSED_DISTINCT_BOUND_PLAN_REVIEW_PENDING_ACTUAL_OBSERVER",[]],"actual distinct bound peer");
 exact(observerPeer.subject,{source:B.observer,plan:B.plan,input:D.observer_input.pin},"peer exact subject");
 exact([observerPeer.distinct,observerPeer.comparisons,observerPeer.static],[true,41,B.observer_static_review.checks],"whole source/plan inverse peer");
 exact(observerPeer.execution,{observer:0,adopter:0,native:0,source:0,type:0},"peer pre-entry scope");
 exact([obs.comparisons,obs.complete_batch,obs.all_current_members_read,obs.current_member_count,obs.admitted_source_count,obs.admitted_full_types,obs.admitted_ordered_audits],[1454,true,true,114,7,19,19],"complete actual observation dimensions");
 exact([observerReceipt.stage,observerReceipt.stage_readback],[B.pre_entry_companion_checkpoint_with_attempt,D.pre_entry_companion_readback.pin],"actual observer receipt retains exact entry stage");
 const oi=values.observer_interface;
 exact([oi.source,oi.plan,oi.input,oi.entry],[B.observer,B.plan,D.observer_input.pin,"observeFinite196Native43(planRaw,input,readMember)"],"complete bound observer interface");
 exact([oi.root_distinct_review.peer,oi.root_distinct_review.checks,oi.root_distinct_review.comparisons,oi.root_distinct_review.findings],[B.observer_peer,B.observer_static_review.checks,41,[]],"interface exact independent review");
 exact(oi.current_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin},"observer original214 scope");
 exact([plan.current_publication_history,plan.complete_validation_preflight,plan.syntax_only_preflight],[B.current_native43_publication_history,B.actual_complete_validation_preflight,B.actual_syntax_preflight],"whole current publication/validation/syntax histories");
 const publicationEntry=values.current_publication_entry,publicationSuccess=values.current_publication_result;
 exact([B.current_native43_publication_history.entry,B.current_native43_publication_history.result,B.current_native43_publication_history.publisher,B.current_native43_publication_history.receipt],[D.current_publication_entry.pin,D.current_publication_result.pin,B.control_publisher,null],"publisher whole records no invented receipt");
 exact([publicationEntry.schema,publicationEntry.status,publicationEntry.entry],["P196_ROOT_NATIVE43_PUBLISHER_ENTRY_V1","ROOT_ENTERING_REVIEWED_PUBLISHER_ONCE","activateFinite196Native43"],"exact current publisher entry");
 for(const[k,p]of Object.entries({publisher:B.control_publisher,controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,peer:plan.frozen.control_peer,release:plan.frozen.release}))exact(publicationEntry[k],p,"actual publisher entry "+k);
 exact([publicationEntry.stage,publicationEntry.stage_readback,publicationEntry.actual_complete_data_gate,publicationEntry.automatic_retry],[B.prepared_publication_checkpoint,D.current_stage_readback.pin,D.current_validation_receipt.pin,false],"reviewed publication stage and data gate");
 const stageReadback=values.current_stage_readback;
 exact([stageReadback.schema,stageReadback.status,stageReadback.commit,stageReadback.tree,stageReadback.parent,stageReadback.paths,stageReadback.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",B.prepared_publication_checkpoint.commit,B.prepared_publication_checkpoint.tree,B.prepared_publication_checkpoint.parent,B.prepared_publication_checkpoint.paths,0],"all prepared publication paths");
 require(stageReadback.checks.length===stageReadback.paths&&stageReadback.checks.every(r=>r.matched===true),"prepared files fully read back");
 exact([publicationSuccess.parent,publicationSuccess.commit,publicationSuccess.activation,publicationSuccess.checks,publicationSuccess.ref.success],[B.origin.stage,B.origin.head,refs.activation,6,true],"actual publisher exact parent and head");
 require(B.prepared_publication_checkpoint.commit!==B.origin.stage,"preparation checkpoint distinguished from actual publisher parent");
 exact([B.current_native43_publication_history.prepared_checkpoint,B.current_native43_publication_history.prepared_checkpoint_readback,B.current_native43_publication_history.actual_parent_checks],[B.prepared_publication_checkpoint,D.current_stage_readback.pin,6],"truthful stage lineage");
 exact([B.current_native43_publication_history.publisher_invocations,B.current_native43_publication_history.native_activations,B.current_native43_publication_history.automatic_retry],[1,1,false],"one current native publication");
 const controlPeer=values.current_control_peer,release=values.current_release;
 exact([controlPeer.schema,controlPeer.status,controlPeer.findings,controlPeer.comparisons,controlPeer.exact_report_reproduced],["P196_ROOT_NATIVE43_DISTINCT_CONTROL_PEER_V1","CLOSED_COMPACT_FINITE196_NATIVE43_CONTROL",[],2159,true],"current control review");
 exact(controlPeer.subject,{controller:plan.frozen.controller,manifest:plan.frozen.manifest,workflow:plan.frozen.workflow,publisher:B.control_publisher},"complete control subject");
 exact(controlPeer.actual_complete_data_gate,D.current_validation_receipt.pin,"actual control data gate");
 exact(release.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH","current flat release");
 for(const k of ["controller","manifest","workflow"])exact(release[k],plan.frozen[k],"release "+k);
 exact([release.peer,release.actual_complete_data_gate,release.prior_closed_data_gate_failures],[plan.frozen.control_peer,D.current_validation_receipt.pin,B.actual_complete_validation_preflight.prior_closed_failures],"release review and all data gate history");
 exact([release.source_compiler_invocations_authorized,release.full_public_types,release.prior_provider_recompilations_authorized,release.automatic_retry_allowed],[9,23,0,false],"literal current authorization");
 const manifest=values.current_manifest;
 exact(D.current_manifest.pin,plan.frozen.manifest,"frozen manifest bytes");
 exact([manifest.baseline,manifest.counts,manifest.build_order],[plan.baseline,plan.counts,plan.targets],"whole frozen authority and ordered targets");
 exact(manifest.public_type_audits_by_module,Object.fromEntries(plan.targets.map(t=>[t.module,t.public_type_audit])),"all complete frozen public type contracts");
 exact(plan.expected_inputs_verified,{manifest:D.current_manifest.pin,baseline:manifest.baseline,verified:plan.targets.map(t=>({module:t.module,source:t.source,driver:t.public_type_audit.source,API:t.api,peer:t.peer})),counts:manifest.counts,excluded_source_count:1163,prior_qualification_scope_unchanged:true,old_source_type_provider_invocations:0,old_original_endpoint_requests:0},"exact current INPUTS_VERIFIED contract");
 const gate=values.current_validation_result,gateReceipt=values.current_validation_receipt,preflight=B.actual_complete_validation_preflight;
 exact([gate.schema,gate.status,gate.findings],["P196_COMPLETE_VALIDATE_INPUTS_DATA_ONLY_RESULT_V1","PASS_COMPLETE_PINNED_VALIDATION",[]],"complete real data gate");
 exact([gateReceipt.schema,gateReceipt.status],["P196_ROOT_NATIVE43_COMPLETE_GATE_SUCCESS_RECEIPT_V1","CLOSED_ACTUAL_COMPLETE_PINNED_DATA_VALIDATION"],"actual data gate receipt");
 exact([preflight.result,preflight.receipt,preflight.envelope,gateReceipt.result,gateReceipt.original_envelope],[D.current_validation_result.pin,D.current_validation_receipt.pin,D.current_validation_envelope.pin,D.current_validation_result.pin,D.current_validation_envelope.pin],"full actual gate result chain");
 exact([gate.input,gateReceipt.input,gateReceipt.checker,gateReceipt.workflow],[preflight.input,preflight.input,preflight.checker,preflight.workflow],"exact executed data gate");
 exact([gateReceipt.controller,gateReceipt.manifest],[plan.frozen.controller,plan.frozen.manifest],"real gate exact frozen controls");
 exact([gate.documents_whole_read,gate.document_bytes,gate.cases.length],[486,65971800,1],"all actual gate input documents");
 const currentCase=gate.cases[0];
 exact([currentCase.name,currentCase.controller,currentCase.manifest,currentCase.actual_outcome,currentCase.matches_expected,currentCase.exception],["fresh_native43_full_validation",plan.frozen.controller,plan.frozen.manifest,"RETURNED",true,null],"actual complete current predicate evaluation");
 exact([currentCase.require_evaluations,currentCase.validate_inputs_distinct_require_sites,currentCase.validate_inputs_unvisited_require_sites,currentCase.require_failures,currentCase.api_adapter_attempts],[5735,1794,[],[],[]],"all exact predicates reached without failure");
 exact(currentCase.inputs_verified,plan.expected_inputs_verified,"real Python input result exact");
 exact([Object.keys(currentCase.selected_exact_functions).length,gate.exact_prior_validation_index_guard.positive_controls,gate.exact_prior_validation_index_guard.negative_controls,gate.exact_prior_validation_index_guard.findings],[10,4,12,[]],"ten exact functions and sixteen AST controls");
 require(gate.exact_prior_validation_index_guard.checks.every(r=>r.matched===true),"all bounded AST controls");
 exact([gateReceipt.actual,gateReceipt.execution,gate.execution],[preflight.actual,preflight.execution,preflight.execution],"actual recorded gate dimensions and execution");
 exact([gateReceipt.prior_closed_failures,gateReceipt.route_closed,gateReceipt.automatic_retry,gateReceipt.source_consumption_added],[preflight.prior_closed_failures,true,false,0],"both prior data failures retained");
 exact([preflight.total_distinct_data_gate_invocations,preflight.total_complete_validations_started,preflight.total_valid_complete_results],[3,1,1],"three distinct gate routes one complete validation");
 exact(plan.transport_preflight,B.current_transport_history,"closed42 transport retained separately");
 exact(plan.native41_zero_entry_history,B.native41_zero_entry_history,"closed41 no-source history literal");
 exact([plan.transport_preflight.actual_current_transport_calls,plan.transport_preflight.current_controller],[null,plan.frozen.controller],"no invented current transport counter");
 exact(plan.transport_preflight.retained_closed_native42,priorAdoption.native42_transport_history,"complete prior42 transport evidence");
 exact(plan.native41_zero_entry_history,priorAdoption.prior_native41_zero_entry_history,"prior zero41 unchanged");
 return{audit,values,D,plan,prior,ledger,priorAdoption,ratification42,obs,native,refs,rb};
}

function validateFinite196Native43Adoption(input){
 const B=NATIVE43_ADOPTION_BINDINGS;
 const metadata=inspectNative43AdopterMetadata(input,B,{equal,textPin});
 const {audit,values,D,plan,prior,ledger,priorAdoption,ratification42,obs,native,refs,rb}=metadata;
 const require=(ok,label)=>{audit.push({name:label,pass:!!ok});if(!ok)throw Error("Native43 adoption input: "+label);};
 const exact=(a,b,label)=>require(equal(a,b),label),copy=x=>JSON.parse(JSON.stringify(x));
 const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 const read=(w,label,pin)=>{require(w&&typeof w.raw==="string"&&pinOK(w.pin),label+" whole wrapper");exact(textPin(w.raw),w.pin,label+" complete bytes");if(pin)exact(w.pin,pin,label+" identity");return JSON.parse(w.raw);};
 const retainedMap=values.historical_native42_input_map,retainedInput=input.retained_native42;
 exact([retainedMap.schema,retainedMap.input_schema,retainedMap.source,retainedMap.bindings],["P196_NATIVE42_ADOPTER_INPUT_MAP_V1","P196_FINITE196_NATIVE42_ADOPTION_BUILDER_INPUT_V1",B.historical_native42_source,B.historical_native42_bindings],"complete retained42 validation interface");
 require(retainedInput&&typeof retainedInput==="object","whole retained42 immutable map hydration");
 exact(retainedInput.schema,retainedMap.input_schema,"retained42 schema");
 exact(Object.keys(retainedInput.documents).sort(),Object.keys(retainedMap.documents).sort(),"all retained42 roles");
 for(const[k,p]of Object.entries(retainedMap.documents))exact(retainedInput.documents[k].pin,p,"retained42 exact role "+k);
 const retained=validateFinite196Native42Adoption(retainedInput);
 exact(retained.status,"EXACT_ACTUAL_OBSERVATION_AND_LITERAL211_PREFIX_VALIDATED","all literal retained42 and historical validators");
 exact(prior.providers,retained.prospectiveProviders,"all actual214 complete provider rows satisfy retained validation");
 exact(prior.providers.slice(0,211),retained.prior.providers,"entire first211 qualification rows literal");
 exact(priorAdoption.source_and_type_admissions,retained.admissions,"three exact actual42 source/type admissions");
 exact([priorAdoption.consumed,priorAdoption.rejected_sources,priorAdoption.uninvoked,priorAdoption.unresolved_sources,priorAdoption.no_source_entry,priorAdoption.held_source_objects],[retained.consumed,retained.rejected,retained.uninvoked,retained.unresolved,retained.notEntered,retained.heldSourceObjects],"entire prior42 mixed partition literal");
 exact(ledger.excluded_source_ids,retained.ids,"all1163 prior consumed identities");
 exact(prior.binary_full_readback,{prior211:retained.prior.binary_full_readback,native42:retainedInput.documents.member_readback.pin},"exact nested prior211/native42 binary custody");
 const union=prior,inv=native.inventory;
 exact([native.result.old_original_endpoint_requests,native.result.git_ref_changes],[0,0],"native result no old endpoint or ref action");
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
  if(consumed.length)exact(obs.restored_providers,214,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===214,"preentry restore scope");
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
  const totalProviders=214+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1163+consumed.length,"only actually consumed fresh identities added");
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
  const heldSourceStates=rejected.filter(s=>s.status==="SOURCE_PASS_TYPE_REJECTED"||s.status==="SOURCE_PASS_TYPE_TIMEOUT");
  const heldSourceObjects=heldSourceStates.map(s=>{
    const t=targets[s.index],folder="source_"+s.index,tf=folder+"_public_types";
    require(s.held_object&&pinOK(s.held_object)&&s.held_object.bytes>0,"positive held original source object "+s.index);
    exact(member(folder+"/"+t.module.split(".").at(-1)+".olean"),s.held_object,"whole held object exact original member "+s.index);
    exact(member(folder+"/SOURCE.lean.txt"),t.source,"literal held source "+s.index);
    exact(member(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"literal rejected type driver "+s.index);
    const qualified=read(D["held_qualified_"+s.index],"held non-adoptable original receipt "+s.index,member(folder+"/QUALIFIED_RECEIPT.json"));
    exact([qualified.index,qualified.module,qualified.source,qualified.original.status,qualified.original.candidate_object,qualified.usable_fresh_object],[s.index,t.module,t.source,"PASS",s.held_object,false],"held original source PASS remains outside qualification "+s.index);
    require(["REJECTED","TIMEOUT"].includes(qualified.imported_type_audit.status),"held imported type audit failed "+s.index);
    exact(qualified.status,"IMPORT_TYPE_AUDIT_"+qualified.imported_type_audit.status,"explicit held qualification failure "+s.index);
    exact(qualified.imported_type_audit.source,t.public_type_audit.source,"held type receipt original driver "+s.index);
    exact([qualified.imported_type_audit.original_subject_proof_recompilations,qualified.imported_type_audit.accepted_provider_source_invocations],[0,0],"no replay in held original type audit "+s.index);
    exact(qualified.original.printed_axioms.map(r=>r.declaration),t.audits,"complete held source audit order "+s.index);
    require(qualified.original.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"held source original standard axiom evidence "+s.index);
    require(!admissions.some(a=>a.index===s.index),"held source cannot enter provider list "+s.index);
    return{index:s.index,module:t.module,source:copy(t.source),object:copy(s.held_object),driver:copy(t.public_type_audit.source),required_public_types:t.public_type_audit.public_type_count,ordered_audits:copy(t.audits),source_receipt:member(folder+"/RECEIPT.json"),type_receipt:member(tf+"/RECEIPT.json"),qualified_receipt:member(folder+"/QUALIFIED_RECEIPT.json"),printed_source_axioms:copy(qualified.original.printed_axioms),original_run:copy(B.origin),disposition:copy(s),admitted:false,source_consumed:true,source_replay_authorized:false,qualification:"Original source PASS; imported type driver failure. Held outside provider authority; separate TYPE-ONLY qualification required."};
  });
  const sourceRejectedOnly=rejected.filter(s=>s.status==="SOURCE_REJECTED"||s.status==="SOURCE_TIMEOUT");
  exact({admitted:admissions.length,consumed:consumed.length,rejected:rejected.length,source_rejected:sourceRejectedOnly.length,held_source_objects:heldSourceObjects.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,public_types:admissions.reduce((n,r)=>n+r.public_types,0),ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),new_object_bytes:newBytes},B.actual_summary,"entire measured current observation partition without held-object admission");
  for(const admission of admissions)require(!union.providers.some(row=>row.module===admission.module||equal(row.source,admission.source)),"new current candidate disjoint from all214 qualified rows");
  const retainedHistories=Object.fromEntries(B.preserved_history_keys.map(key=>[key,copy(priorAdoption[key])]));
  exact([prior.providers.length+admissions.length,ledger.count+consumed.length],[totalProviders,ids.length],"derive actual214 successor and exact consumed-marker ledger");
  const prospectiveProviders=[...prior.providers,...admissions];
  exact(prospectiveProviders.slice(0,214),prior.providers,"all first214 complete rows remain literal");
  require(new Set(prospectiveProviders.map(r=>r.module)).size===prospectiveProviders.length,"no current qualified module replacement");
  exact(prospectiveProviders.reduce((n,r)=>n+r.object.bytes,0),123699920+newBytes,"derived prospective total original object bytes");
 return{schema:"P196_NATIVE43_ADOPTION_PREFLIGHT_CONTEXT_V1",status:"EXACT_ACTUAL_OBSERVATION_AND_LITERAL214_PREFIX_VALIDATED",audit,values,D,retained,plan,prior,ledger,priorAdoption,ratification42,union,obs,native,refs,rb,admissions,consumed,uninvoked,rejected,unresolved,notEntered,states,selectedEvidence,heldSourceObjects,sourceRejectedOnly,newBytes,totalProviders,ids,retainedHistories,prospectiveProviders,complete_partition:obs.complete_batch,actual_adopter_invocations:0};
}

function buildFinite196Native43Adoption(input){
  const v=validateFinite196Native43Adoption(input),B=NATIVE43_ADOPTION_BINDINGS;
  const {D,plan,prior,ledger,priorAdoption,ratification42,obs,native,refs,admissions,consumed,uninvoked,rejected,unresolved,notEntered,states,selectedEvidence,heldSourceObjects,sourceRejectedOnly,newBytes,totalProviders,ids,retainedHistories}=v;
  const copy=x=>JSON.parse(JSON.stringify(x));
  const require=(ok,label)=>{if(!ok)throw Error("Native43 adoption output: "+label);};
  const exact=(a,b,label)=>require(equal(a,b),label);
  const wrap=data=>{const raw=JSON.stringify(data,null,2)+"\n";return{pin:textPin(raw),raw,data};};
  const providers=[...prior.providers,...admissions];
  exact(providers.slice(0,214),prior.providers,"complete first214 provider rows remain literal");
  require(new Set(providers.map(r=>r.module)).size===providers.length,"no qualified module replacement");
  exact(providers.reduce((n,r)=>n+r.object.bytes,0),B.prior_object_bytes+newBytes,"complete prospective object-byte sum");
  exact({providers:providers.length,exclusions:ids.length,new_admissions:admissions.length,new_bytes:newBytes},B.derived_dimensions,"actual candidate union dimensions");
  const adoption={
    schema:"P196_FINITE196_NATIVE43_ROOT_ADOPTION_V1",
    status:obs.complete_batch?"VERIFIED_COMPLETE_NATIVE43_PARTITION":obs.status==="VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"?"VERIFIED_NATIVE43_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY":"VERIFIED_INCOMPLETE_NATIVE43_OUTPUT_WITH_EXACT_CONSUMPTION",
    ...copy(retainedHistories),
    origin:copy(B.origin),inventory:refs.inventory,custody:refs.custody,
    observer:B.observer,observer_plan:B.plan,observer_input:D.observer_input.pin,
    observer_result:D.observation.pin,observer_peer:D.observer_peer.pin,
    actual_observer_entry:D.observer_entry.pin,actual_observer_receipt:D.observer_receipt.pin,
    actual_observer_invocations:B.observer_execution.actual_observer_invocations,
    complete_results:B.observer_execution.complete_results,valid_results:B.observer_execution.valid_results,
    original_job_log_requests:B.observer_execution.original_job_log_requests,
    observer_execution:copy(B.observer_execution),
    prior_actual214:D.prior_providers.pin,prior_current1163:D.prior_consumption.pin,
    prior_native42_adoption:D.prior_adoption.pin,prior_native42_ratification:D.prior_ratification.pin,
    prior_native42_ratification_record:copy(ratification42),
    prior_native42_observer_execution:copy(priorAdoption.observer_execution),
    prior_native42_observer_result:priorAdoption.observer_result,
    prior_native42_actual_observer_entry:priorAdoption.actual_observer_entry,
    prior_native42_actual_observer_receipt:priorAdoption.actual_observer_receipt,
    prior_native42_data_adopter_history:{source:B.historical_native42_source,bindings:B.historical_native42_bindings,input_map:D.historical_native42_input_map.pin,entry:D.prior_adopter_entry.pin,result:D.prior_adopter_result.pin,receipt:D.prior_adopter_receipt.pin,peer:D.prior_adopter_peer.pin,postcheck:D.prior_adopter_postcheck.pin,actual_invocations:1,complete_results:1},
    prior_native42_publication_history:copy(priorAdoption.current_native42_publication_history),
    prior_native42_complete_validation_preflight:copy(priorAdoption.complete_validation_preflight),
    prior_native42_syntax_only_preflight:copy(priorAdoption.syntax_only_preflight),
    prior_native42_original_execution_authority:copy(priorAdoption.original_execution_authority),
    prior_native42_plan_closed_route_snapshot:copy(plan.prior_actual_authority.native42_closed_routes),
    historical_native42_source:B.historical_native42_source,historical_native42_bindings:B.historical_native42_bindings,
    historical_native42_input_map:B.historical_native42_input_map,
    original_execution_authority:{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin,provider_count:214,total_object_bytes:B.prior_object_bytes,manifest:D.current_manifest.pin},
    complete_validation_preflight:copy(B.actual_complete_validation_preflight),syntax_only_preflight:copy(B.actual_syntax_preflight),
    current_native43_publication_history:copy(B.current_native43_publication_history),
    prior_native41_zero_entry_history:copy(B.native41_zero_entry_history),
    native42_transport_history:copy(priorAdoption.native42_transport_history),
    current_native43_transport_history:copy(B.current_transport_history),
    frozen_manifest_identity:copy(B.frozen_manifest_identity),current_native43_manifest_identity:D.current_manifest.pin,no_native41_adoption_invented:true,
    companion_physical_checkpoint:copy(B.actual_companion_checkpoint),companion_physical_readback:D.companion_stage_readback.pin,
    physical_checkpoint:copy(B.actual_physical_checkpoint),physical_readback:D.physical_stage_readback.pin,
    whole_member_readback:D.member_readback.pin,binary_full_readback:D.member_readback.pin,
    original_raw_tree:native.inventory.raw_tree,original_raw_tree_record:D.raw_tree_metadata.pin,
    comparisons:obs.comparisons,findings:[],complete_batch:obs.complete_batch,complete_partition:copy(v.complete_partition),
    source_and_type_admissions:admissions,rejected_sources:rejected,consumed,uninvoked,
    unresolved_sources:unresolved,no_source_entry:notEntered,source_dispositions:copy(states),
    selected_source_evidence:selectedEvidence,held_source_objects:heldSourceObjects,source_rejected_only:sourceRejectedOnly,
    held_source_recompilation_authorized:false,original_provider_count:214,admission_base_provider_count:214,
    provider_count_after_admission:totalProviders,prior_provider_scopes_unchanged:true,first214_complete_rows_literal:true,
    new_original_object_bytes:newBytes,provider_recompilations:0,original_failed_held_driver_credit:0,held_source_consumption_delta:0,
    global_status:copy(priorAdoption.global_status),closed_original_routes:copy(priorAdoption.closed_original_routes),
    additional_prior_closed_routes:copy(priorAdoption.additional_prior_closed_routes),
    qualification:"All214 complete previously qualified provider rows and every historical source/type scope remain literal. Only actual Native43 source plus imported complete-type PASS candidates are appended. Source rejection, held source objects, explicit uninvoked, unresolved and zero-entry states remain distinct; no prior source or type is recompiled.",
    native43_route_owner:"Root alone owns current route closure. This data-only helper performs no original endpoint, observer, native, compiler, provider restore, publication or ref action."
  };
  for(const key of B.preserved_history_keys)exact(adoption[key],priorAdoption[key],"complete historical field retained "+key);
  exact(adoption.prior_native42_original_execution_authority,priorAdoption.original_execution_authority,"original211 Native42 runtime provenance retained separately");
  exact(adoption.prior_native39_concurrent_held_qualification_union,priorAdoption.prior_native39_concurrent_held_qualification_union,"historical205 held union provenance retained separately");
  const adoptionDoc=wrap(adoption);
  const current={
    schema:"P196_CURRENT_ORIGINAL"+ids.length+"_CONSUMPTION_V1",status:"ROOT_ADOPTED_CURRENT_EXACT"+ids.length,
    prior_context:D.prior_consumption.pin,prior_count:1163,retained_held_type_qualification:priorAdoption.prior_held_type_adoption,held_source_consumption_delta:0,
    native43_adoption:adoptionDoc.pin,native43_observation:D.observation.pin,native43_inventory:refs.inventory,
    entered_native43:consumed,entered_native43_count:consumed.length,native43_uninvoked:uninvoked,
    native43_unresolved:unresolved,native43_no_source_entry:notEntered,excluded_source_ids:ids,count:ids.length,
    ordering:"SORTED_UNION_PRIOR1163_AND_EXACT_NATIVE43_SOURCE_CONSUMED_MARKERS",
    source_or_provider_or_audit_execution_by_author:0,historical_registry_or_ledger_writes:0,original_endpoint_requests:0
  };
  exact(current.excluded_source_ids,[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort(),"only exact original source consumptions added");
  const currentDoc=wrap(current);
  const pool={
    schema:"P196_ACTUAL"+totalProviders+"_QUALIFIED_PROVIDER_TABLE_V1",
    status:obs.complete_batch?"ACTUAL_COMPLETE_FINITE196_NATIVE43_PARTITION_ADOPTED":"ACTUAL_VERIFIED_PARTIAL_FINITE196_NATIVE43_EVIDENCE_ADOPTED",
    retained_actual214:D.prior_providers.pin,retained_native42_adoption:D.prior_adoption.pin,
    retained_held_type_adoption:priorAdoption.prior_held_type_adoption,adoption:adoptionDoc.pin,["current"+ids.length]:currentDoc.pin,providers,
    counts:{prior_qualified:214,original_runtime_qualified:214,new_source_and_type_admissions:admissions.length,providers:totalProviders,total_object_bytes:B.prior_object_bytes+newBytes,new_object_bytes:newBytes,new_public_types:admissions.reduce((n,r)=>n+r.public_types,0),new_ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),held_source_consumption_delta:0,held_source_recompilations:0},
    binary_full_readback:{prior214:copy(prior.binary_full_readback),native43:D.member_readback.pin},
    qualification:"First214 complete provider rows are literal. Only exact current Native43 source plus imported complete-type candidates are appended. Rejected, unresolved and uninvoked sources are not providers; no historical proof/type credit is enlarged."
  };
  exact(pool.providers.reduce((n,r)=>n+r.object.bytes,0),pool.counts.total_object_bytes,"derived complete provider object bytes");
  const poolDoc=wrap(pool);
  return{
    schema:"P196_FINITE196_NATIVE43_ADOPTION_BUILDER_RESULT_V1",status:"DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",
    documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc},
    counts:{original_runtime_providers:214,prior_providers:214,admitted:admissions.length,providers:totalProviders,entered:consumed.length,rejected:rejected.length,source_rejected:sourceRejectedOnly.length,held_source_objects:heldSourceObjects.length,held_source_object_bytes:heldSourceObjects.reduce((n,r)=>n+r.object.bytes,0),uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,exclusions:ids.length,new_public_types:pool.counts.new_public_types,new_ordered_audits:pool.counts.new_ordered_audits,total_object_bytes:pool.counts.total_object_bytes,held_source_consumption_delta:0},
    complete_batch:obs.complete_batch,validation:{current_comparisons:v.audit.length,current_findings:[],retained_native42_complete_validation:true},
    execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},
    root_action_required:"Root alone reviews, invokes once, publishes and adopts these derived immutable documents."
  };
}
