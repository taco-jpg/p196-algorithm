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

const NATIVE21_ADOPTION_BINDINGS={"schema":"P196_FINITE196_NATIVE21_ADOPTION_BINDINGS_V1","plan":{"git_blob":"4e88899648e8397f0653444637b68222fadee079","bytes":236933,"sha256":"c7c4eaf2432bf4a9a45cdcce1b5058248ea58a0875fca933218675beadba185a"},"observer":{"git_blob":"9758e091dc046b96369715feff86d100a58f31c4","bytes":29366,"sha256":"aac711df0b9f503cf244976c95711ed0e89aab4df1c3c20e16e2d178e32481f9"},"observer_schema":{"git_blob":"e52bea42fa4ebe5715f67a49d3e4791c0359cec1","bytes":8932,"sha256":"c4e5266a735047cac19f0c3cc6f5236e547f59d404d0b214d2cc4d5577a535a0"},"observer_peer":{"git_blob":"920b6da702b5a167216879b16ae8a370e7fc9336","bytes":3203,"sha256":"a323909cf74a91902513347672ec6678acc8716317fb2731a122758ae9abf6a9"},"prior_providers":{"git_blob":"87933b21d88072db31a3733ba76a88a31880081c","bytes":703817,"sha256":"5f49eb8de1c8c4f603363e0e8e4116f9476164b5b8f4fc0aa2baa68af20a037c"},"prior_consumption":{"git_blob":"338203bbf05557f8830bd8f07a955af6ec9c1f2e","bytes":53791,"sha256":"03a477e7962ffdc7e1cadff85965afb7a32ed183def222c27259ac615eb2067f"},"prior_adoption":{"git_blob":"261c3391648cd9d5581ccd66962112875502a26d","bytes":30912,"sha256":"c10e365f6b61b96dac76e1a213cdf038aa3e5130c821224b1e7540ca58b622cd"},"origin":{"run_id":53194254423,"job_id":164726450131,"head":"2fde3980317d01934fd35259492d77127cd87a34","stage":"f773d151d1600c04a0cd13334c9c0b47167dc54e","attempt":1,"run_number":1},"expected_counts":{"copied_providers":156,"copied_object_bytes":82999824,"new_sources":5,"source_bytes":38761,"drivers":5,"driver_bytes":5979,"public_types":11,"ordered_audits":11},"parent_schemas":{"providers":"P196_ACTUAL156_QUALIFIED_PROVIDER_TABLE_V1","current":"P196_CURRENT_ORIGINAL1071_CONSUMPTION_V1","adoption":"P196_FINITE196_NATIVE20_ROOT_ADOPTION_V1"},"historical_native11_pre_entry":{"closure":{"git_blob":"b2c7ec06304b93204cb5f67e1b79aa5426443d37","bytes":6495,"sha256":"d8eb74a4a965ac99fd75702745bde8023c0c2954952e3259fe91739a29514805"},"status":"CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY","source_entries":0,"type_entries":0,"admissions":0,"consumption_delta":0,"actual_observer_invocations":0,"retained_authority":{"adoption":{"git_blob":"737545e4e9212e2675baa2e8200ed6d2d9ca96b9","bytes":51744,"sha256":"da02b2ba7f2a373e984dd22d21168e2f24ab9bb8e95fc3854f82b37b7aac869a"},"actual127":{"git_blob":"4f02b3f52166e8990e2f20c9f2b2892ade9b0f28","bytes":524384,"sha256":"c43a7e877c601875faf7708c5a6f4b4615ec16ea6aa0c7398654c8672b5746da"},"current1033":{"git_blob":"708a03f97f0c1bbef749111990714e67cd05c71a","bytes":52313,"sha256":"20874ead933eef365025266a2bae914444ad63896c9b21e06838a8218d721665"}},"all_selected_sources_remain_unentered":true},"prior_native12_adoption":{"git_blob":"2e001c14b733a1586bbc3c59a88cf0d230514521","bytes":36316,"sha256":"9cd2bef2690fa0ac4edb1e3d8e043e2e61645ca2b15592bb1b0899d1b3104031"},"prior_held_base_safety_adoption":{"git_blob":"18824a3472d6f46ea179a80c35663500ea47acee","bytes":22204,"sha256":"1adbadc1c7a391d15690dae59f4f89e034fe54380f16716f7602b1f70e70040c"},"actual_evidence":{"observation":{"git_blob":"589dd06e55261d8a0b83957676491eb01754d166","bytes":81916,"sha256":"20be7b0261840ef195ee5b9aca820e137566250f9d9484a041e793dcfeb4c9ef"},"observer_input":{"git_blob":"0700d30a074c5922d38dad93d312d8fab40350c5","bytes":39760,"sha256":"26be61c0f905bf8047c373d8b93e6fe34ad65419a78b3673c71ced9f28616b39"},"member_readback":{"git_blob":"ef2e40db6990fa54569272d27d5d060ef7b95baf","bytes":18265,"sha256":"0986fb7412f910134d36fff0e1e6dbcc6071a9953710471d55f3cbb1b4217e5a"},"custody":{"git_blob":"44e53108e989bbefee56de045dd0f1a452bb47eb","bytes":3379,"sha256":"06701c1dbde882991a5f97ce241edf1f5ef56dd993a439baf220127a5d97fc32"},"physical_stage_readback":{"git_blob":"a509014a76da9ec38226e77758d106454e5046ff","bytes":18237,"sha256":"2675e0ddec11fa815bd22c7682243623f8a51b64f8c2dac5b26374a927aed1bf"},"physical_commit":"3f380ba1eb6149edb1ed48bb6e430f9fad704e92","raw_tree":"88afa79f5d87e14d266e5870f35cb03c4a9e0053"},"observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native16_observer_execution":{"actual_observer_invocations":2,"complete_results":1,"original_job_log_requests":1,"first_invocation_status":"UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE","first_invocation_completion":"NOT_ASSERTED","invalid_serialization":{"git_blob":"0967ef424bce6791893e9a57bb952f80fd536e93","bytes":3,"sha256":"ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"}},"prior_native16_observer_history":{"observer":{"git_blob":"ff0d8877452e0e2e1b3f5e60d5b1105b4d207a24","bytes":29366,"sha256":"01b382470205df761af52ba423549117c15d60f01e8a7d8cc2d7d8bc6587b8f9"},"plan":{"git_blob":"0c2253aa9c204ec2b66b2882ec1419aa23f36c3b","bytes":199180,"sha256":"66935364388ba11ee46d2942162ce33687d41fb042a49d98dd16ed6160edf7a6"},"input":{"git_blob":"e5cc0fc760b0433c7d93097352f3cbaea6dcb622","bytes":41191,"sha256":"8f74217b4d397cd68da02f0afec94beacca6eaec7cc7ad83782d277e67436785"},"valid_observation":{"git_blob":"c3385d0d457f3556ba036fcec99f566839d50c08","bytes":89029,"sha256":"40cd48ea1b06a4635a27cd81f2b4a19f8da5f08c87ee5a46ec84cae182f4d8ea"},"error_history":{"git_blob":"5d748b2338827d01f3cb93342d786c06969302e7","bytes":1475,"sha256":"e64de71e8f4fd1277ed81b8e074b4ff3827a9cfd72e8c0880a415ad4dada9a6d"},"ratification":{"git_blob":"4d837c8e839728dc9bf1c096d27c7f9984caad6c","bytes":3897,"sha256":"4447609be3ab827a1421101e92e682ccd413fdbaa3f1aefd568ad2a015b7fc44"}},"prior_native17_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native17_ratification":{"git_blob":"b257cd6900e2b524fa525d7d11575f766068309f","bytes":3724,"sha256":"42bfb8ee5a499ef565c48d0037e4489fc86da037ae4983d6ec2f1504e0356f7e"},"prior_native18_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native18_ratification":{"git_blob":"4c893c6a850becf69f18b2ca03cc345866f2bcb0","bytes":4057,"sha256":"c93e30e06af69a501754e8c62d5ba3bbaef98df5c4f9faaf201b2fc541cff10f"},"prior_native19_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native19_ratification":{"git_blob":"5d7cae83d7adfbabef03ec04eed0755036ad6c1c","bytes":3985,"sha256":"d2d75033eeab0036323ac3b6a033f58d52378e2e4f28850c9bba2148ccfba91d"},"prior_native20_observer_execution":{"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1},"prior_native20_ratification":{"git_blob":"657d6c000f8f4923c84dda6c8cdc3bd4a2955bf7","bytes":4696,"sha256":"9270d0b9f4683c1a017b8c5ff379b4629221f1b8f599a5c8ebe2d5871e24d323"}};
function buildFinite196Native21Adoption(input){
  const B=NATIVE21_ADOPTION_BINDINGS;
  const require=(ok,label)=>{if(!ok)throw Error("Native21 adoption input: "+label);};
  const exact=(a,b,label)=>require(equal(a,b),label);
  const pinOK=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
  require(pinOK(B.observer_peer),"final Root observer peer is bound");
  for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback"])require(pinOK(B.actual_evidence[k]),"final actual evidence pin "+k);
  for(const k of ["physical_commit","raw_tree"])require(typeof B.actual_evidence[k]==="string"&&/^[0-9a-f]{40}$/.test(B.actual_evidence[k]),"final actual evidence identity "+k);
  const copy=v=>JSON.parse(JSON.stringify(v));
  const read=(d,label,expected)=>{
    require(d&&typeof d.raw==="string"&&pinOK(d.pin),label+" full document");
    exact(textPin(d.raw),d.pin,label+" whole-byte pin");
    if(expected)exact(d.pin,expected,label+" immutable authority");
    return JSON.parse(d.raw);
  };
  const wrap=data=>{const raw=JSON.stringify(data,null,2)+"\n";return{pin:textPin(raw),raw,data};};
  require(input&&input.schema==="P196_FINITE196_NATIVE21_ADOPTION_BUILDER_INPUT_V1","exact input schema");
  const D=input.documents;
  require(D&&typeof D==="object","complete documents");
  const plan=read(D.plan,"plan",B.plan);
  const prior=read(D.prior_providers,"prior156",B.prior_providers);
  const ledger=read(D.prior_consumption,"prior1071",B.prior_consumption);
  const priorAdoption=read(D.prior_adoption,"prior Native20 complete adoption",B.prior_adoption);
  const obs=read(D.observation,"Root actual observation",B.actual_evidence.observation);
  const observedInput=read(D.observer_input,"Root actual observer input",B.actual_evidence.observer_input);
  const rb=read(D.member_readback,"complete current-member readback",B.actual_evidence.member_readback);
  const priorObserverHistory=read(D.prior_observer_error_history,"prior Native16 Root host-error history",B.prior_native16_observer_history.error_history);
  exact([priorObserverHistory.schema,priorObserverHistory.status,priorObserverHistory.first_invocation,priorObserverHistory.native_or_original_replays],["P196_NATIVE16_ROOT_OBSERVER_HOST_ERROR_V1","UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE",1,0],"prior Native16 failed serialization history");
  exact([priorObserverHistory.observer,priorObserverHistory.plan,priorObserverHistory.input],[B.prior_native16_observer_history.observer,B.prior_native16_observer_history.plan,B.prior_native16_observer_history.input],"prior Native16 reviewed observer and actual input");
  exact(priorObserverHistory.invalid_serialization,B.prior_native16_observer_execution.invalid_serialization,"prior invalid serialization retained separately");
  require(!equal(priorObserverHistory.invalid_serialization,D.observation.pin),"prior invalid serialization cannot be current evidence");
  exact(priorAdoption.prior_native16_observer_execution,B.prior_native16_observer_execution,"prior Native16 exact adopted invocation accounting");
  exact([B.prior_native16_observer_execution.actual_observer_invocations,B.prior_native16_observer_execution.complete_results,B.prior_native16_observer_execution.original_job_log_requests],[2,1,1],"truthful prior Native16 two invocations and one retained result");
  exact(plan.prior_actual_authority.prior_native16_observer_error_history,B.prior_native16_observer_history.error_history,"plan retains prior Native16 error history");
  exact(plan.prior_actual_authority.prior_native16_ratification,B.prior_native16_observer_history.ratification,"plan retains prior Native16 ratification");
  exact([B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.original_job_log_requests],[1,1,1],"separately Root-bound current Native21 invocation accounting");
  exact(priorAdoption.prior_native17_observer_execution,B.prior_native17_observer_execution,"prior Native17 exact adopted invocation accounting");
  exact([B.prior_native17_observer_execution.actual_observer_invocations,B.prior_native17_observer_execution.complete_results,B.prior_native17_observer_execution.original_job_log_requests],[1,1,1],"prior Native17 one awaited observation and one retained result");
  exact(priorAdoption.prior_native16_observer_error_history,B.prior_native16_observer_history.error_history,"prior adoption retains exact Native16 host-error history");
  exact(priorAdoption.prior_native16_ratification,B.prior_native16_observer_history.ratification,"prior adoption retains exact Native16 ratification");
  exact(plan.prior_actual_authority.adoption,B.prior_adoption,"plan immediate Native20 adoption");
  exact(plan.prior_actual_authority.ratification,B.prior_native20_ratification,"plan immediate Native20 ratification");
  exact(priorAdoption.prior_native18_observer_execution,B.prior_native18_observer_execution,"prior Native18 exact adopted invocation accounting");
  exact([B.prior_native18_observer_execution.actual_observer_invocations,B.prior_native18_observer_execution.complete_results,B.prior_native18_observer_execution.original_job_log_requests],[1,1,1],"prior Native18 one awaited observation and one retained result");
  exact(priorAdoption.prior_native17_ratification,B.prior_native17_ratification,"prior adoption retains exact Native17 ratification");
  exact(plan.prior_actual_authority.prior_native17_ratification,B.prior_native17_ratification,"plan retains Native17 ratification");
  exact(priorAdoption.prior_native19_observer_execution,B.prior_native19_observer_execution,"prior Native19 exact adopted invocation accounting");
  exact([B.prior_native19_observer_execution.actual_observer_invocations,B.prior_native19_observer_execution.complete_results,B.prior_native19_observer_execution.original_job_log_requests],[1,1,1],"prior Native19 one awaited observation and one retained result");
  exact(priorAdoption.prior_native18_ratification,B.prior_native18_ratification,"prior adoption retains exact Native18 ratification");
  exact(plan.prior_actual_authority.prior_native18_ratification,B.prior_native18_ratification,"plan retains Native18 ratification");
  exact(priorAdoption.observer_execution,B.prior_native20_observer_execution,"prior Native20 exact adopted invocation accounting");
  exact([B.prior_native20_observer_execution.actual_observer_invocations,B.prior_native20_observer_execution.complete_results,B.prior_native20_observer_execution.original_job_log_requests],[1,1,1],"prior Native20 one awaited observation and one retained result");
  exact(priorAdoption.prior_native19_ratification,B.prior_native19_ratification,"prior adoption retains exact Native19 ratification");
  exact(plan.prior_actual_authority.prior_native19_ratification,B.prior_native19_ratification,"plan retains Native19 ratification");
  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[1,2,1,1],"prior Native20 exact partial-success partition");
  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","EXPLICIT_UNINVOKED"],"prior Native20 complete dispositions");
  exact(priorAdoption.source_and_type_admissions[0].source.git_blob,"6ce5a9e58079675f8c4295de0aa7123c8ea02588","prior admitted Scalar identity");
  exact(priorAdoption.rejected_sources[0].source.git_blob,"9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c","prior rejected AllFrames identity");
  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected AllFrames consumed but not qualified");
  exact(priorAdoption.uninvoked[0].source.git_blob,"c2d52d804dfb04275751cd47db49d3fdba660985","prior uninvoked consumer identity");
  exact([priorAdoption.uninvoked[0].status,priorAdoption.uninvoked[0].consumed],["EXPLICIT_UNINVOKED",false],"prior consumer has no source consumption");
  for(const k of ["unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native20 explicit empty scope "+k);
  exact(plan.counts,B.expected_counts,"frozen selected counts");
  exact(plan.historical_native11_pre_entry,B.historical_native11_pre_entry,"closed Native11 history only; no admission or consumption");
  exact(plan.expected_run,{id:B.origin.run_id,head:B.origin.head,stage:B.origin.stage,attempt:1,run_number:1,job_name:"preserve-original-bytes",source_step:"Copy156 exact existing objects and verify frozen fresh Lean sources",job_id:B.origin.job_id},"fixed original origin");
  exact([prior.schema,ledger.schema,priorAdoption.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption],"unchanged baseline schemas");
  exact([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[156,156,82999824],"actual156 baseline");
  exact(prior.adoption,B.prior_adoption,"baseline original adoption");
  exact(prior.current1071,B.prior_consumption,"baseline consumption authority");
  exact(plan.baseline.actual156,B.prior_providers,"plan baseline156");
  exact(plan.baseline.current1071,B.prior_consumption,"plan baseline1071");
  exact(plan.baseline.native20_adoption,B.prior_adoption,"plan current Native20 admission");
  exact(prior.retained_actual155,plan.baseline.actual155,"literal retained actual155 authority");
  exact(priorAdoption.prior_actual155,prior.retained_actual155,"prior adoption retained actual155");
  exact(plan.baseline.held_base_safety_adoption,B.prior_held_base_safety_adoption,"plan separate held BaseSafety admission");
  exact(priorAdoption.prior_held_base_safety_adoption,B.prior_held_base_safety_adoption,"prior Native20 retained held admission");
  exact(plan.baseline.native12_adoption,B.prior_native12_adoption,"plan retained Native12 authority");
  exact(priorAdoption.prior_native12_adoption,B.prior_native12_adoption,"prior Native20 retained Native12 authority");
  exact(plan.held_base_safety_actual_authority.adoption,B.prior_held_base_safety_adoption,"exact separately qualified source and corrected-type origin");
  exact(plan.held_base_safety_actual_authority.source_consumption_delta,0,"held qualification consumes no additional source");
  require(Array.isArray(ledger.excluded_source_ids)&&ledger.count===1071&&ledger.excluded_source_ids.length===1071&&new Set(ledger.excluded_source_ids).size===1071,"exact unique prior consumption");
  require(Array.isArray(prior.providers)&&new Set(prior.providers.map(r=>r.module)).size===156,"unique prior modules");
  exact(prior.providers.reduce((n,r)=>n+r.object.bytes,0),82999824,"prior object total");
  require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"exact observed input schema");
  const refs={},native={};
  for(const name of ["run","jobs","result","inventory","activation","custody"]){
    const d=observedInput.documents[name];native[name]=read(d,"native "+name);refs[name]=d.pin;
  }
  exact(obs.schema,"P196_FINITE196_NATIVE21_OBSERVATION_V1","observation schema");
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
  exact([custody.schema,custody.status,custody.run_id,custody.job_id,custody.head],["P196_FINITE196_NATIVE21_ROOT_CUSTODY_V1","ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE",B.origin.run_id,B.origin.job_id,B.origin.head],"Root current custody");
  for(const name of ["run","jobs","result","inventory","activation"])exact(custody.documents[name],refs[name],"Root authenticated "+name);
  require(custody.complete_current_member_access===true&&pinOK(custody.original_job_log),"complete Root byte custody");
  exact(native.result.inventory,refs.inventory,"result inventory pointer");
  exact([native.result.run_id,native.result.head],[B.origin.run_id,B.origin.head],"result origin");
  exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE21_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"original inventory");
  require(Array.isArray(inv.files)&&inv.files.length===inv.file_count,"full current inventory");
  exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"observer read every current member");
  exact([rb.schema,rb.status,rb.inventory],["P196_NATIVE21_CURRENT_MEMBER_READBACK_V1","ALL_WHOLE_ORIGINAL_CURRENT_MEMBERS_MATCH",refs.inventory],"exact complete current-byte readback");
  require(Array.isArray(rb.files)&&rb.files.length===inv.files.length,"complete readback cardinality");
  exact([rb.member_count,rb.unique_blob_count,rb.total_bytes],[inv.file_count,inv.unique_blob_count,inv.total_bytes],"readback totals");
  exact(custody.member_readback,D.member_readback.pin,"Root authenticated exact readback document");
  exact([rb.origin.run_id,rb.origin.job_id,rb.origin.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"readback original origin");
  exact([rb.physical_checkpoint,custody.physical_commit,inv.raw_tree],[B.actual_evidence.physical_commit,B.actual_evidence.physical_commit,B.actual_evidence.raw_tree],"readback physical original bytes");
  exact(rb.physical_prefix,plan.checkpoint_root+"/original/raw/","exact physical current-member prefix");
  exact(rb.physical_stage_readback,B.actual_evidence.physical_stage_readback,"exact physical stage readback authority");
  require(/^[0-9a-f]{40}$/.test(rb.physical_checkpoint),"physical current-byte commit");
  const members=new Map(),seenReadback=new Set();
  for(const row of inv.files){require(typeof row.path==="string"&&!members.has(row.path)&&pinOK(row.pin),"unique exact original member");members.set(row.path,row.pin);}
  for(const row of rb.files){require(members.has(row.path)&&!seenReadback.has(row.path),"one readback per original member");seenReadback.add(row.path);exact(row.pin,members.get(row.path),"readback expected "+row.path);exact(row.status,"WHOLE_CURRENT_BYTES_MATCH","Root complete actual-byte match "+row.path);}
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
  if(consumed.length)exact(obs.restored_providers,156,"all original provider copies before entry");
  else require(obs.restored_providers===0||obs.restored_providers===156,"preentry restore scope");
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
  const totalProviders=156+admissions.length,newBytes=admissions.reduce((n,r)=>n+r.object.bytes,0);
  const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();
  exact(ids.length,1071+consumed.length,"only actually consumed fresh identities added");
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
    schema:"P196_FINITE196_NATIVE21_ROOT_ADOPTION_V1",
    status:obs.complete_batch?"VERIFIED_COMPLETE_NATIVE21_PARTITION":obs.status==="VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"?"VERIFIED_NATIVE21_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY":"VERIFIED_INCOMPLETE_NATIVE21_OUTPUT_WITH_EXACT_CONSUMPTION",
    origin,inventory:refs.inventory,custody:refs.custody,observer:B.observer,observer_plan:B.plan,
    observer_input:D.observer_input.pin,observer_result:D.observation.pin,observer_peer:B.observer_peer,
    actual_observer_invocations:B.observer_execution.actual_observer_invocations,
    complete_results:B.observer_execution.complete_results,original_job_log_requests:B.observer_execution.original_job_log_requests,
    observer_execution:copy(B.observer_execution),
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
    original_provider_count:156,provider_count_after_admission:totalProviders,
    prior_actual156:B.prior_providers,prior_adoption:B.prior_adoption,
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
    native21_route_owner:"Root alone owns route closure; this data-only helper performs no original endpoint, observer, native or ref action."
  };
  const adoptionDoc=wrap(adoption);
  const current={
    schema:"P196_CURRENT_ORIGINAL"+ids.length+"_CONSUMPTION_V1",
    status:"ROOT_ADOPTED_CURRENT_EXACT"+ids.length,
    prior_context:B.prior_consumption,prior_count:1071,native21_adoption:adoptionDoc.pin,
    native21_observation:D.observation.pin,native21_inventory:refs.inventory,
    entered_native21:consumed,entered_native21_count:consumed.length,native21_uninvoked:uninvoked,
    native21_unresolved:unresolved,native21_no_source_entry:notEntered,
    excluded_source_ids:ids,count:ids.length,
    ordering:"SORTED_UNION_PRIOR1071_AND_EXACT_NATIVE21_SOURCE_CONSUMED_MARKERS",
    source_or_provider_or_audit_execution_by_author:0,historical_registry_or_ledger_writes:0,original_endpoint_requests:0
  };
  const currentDoc=wrap(current),providers=[...prior.providers,...admissions];
  exact(providers.slice(0,156),prior.providers,"first156 complete rows remain literal");
  require(new Set(providers.map(r=>r.module)).size===providers.length,"no qualified module replacement");
  const pool={
    schema:"P196_ACTUAL"+totalProviders+"_QUALIFIED_PROVIDER_TABLE_V1",
    status:obs.complete_batch?"ACTUAL_COMPLETE_FINITE196_NATIVE21_PARTITION_ADOPTED":"ACTUAL_VERIFIED_PARTIAL_FINITE196_NATIVE21_EVIDENCE_ADOPTED",
    retained_actual156:B.prior_providers,adoption:adoptionDoc.pin,
    ["current"+ids.length]:currentDoc.pin,
    providers,counts:{prior_qualified:156,new_source_and_type_admissions:admissions.length,providers:totalProviders,total_object_bytes:82999824+newBytes,new_object_bytes:newBytes,new_public_types:admissions.reduce((n,r)=>n+r.public_types,0),new_ordered_audits:admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)},
    binary_full_readback:{prior156:copy(prior.binary_full_readback),native21:D.member_readback.pin},
    qualification:"First156 provider rows are literal. Only exact actual Native21 source+full-type admissions are appended. Rejected, unresolved and uninvoked sources are not providers; no old proof/type credit is enlarged."
  };
  exact(pool.providers.reduce((n,r)=>n+r.object.bytes,0),pool.counts.total_object_bytes,"derived total object bytes");
  const poolDoc=wrap(pool);
  return{schema:"P196_FINITE196_NATIVE21_ADOPTION_BUILDER_RESULT_V1",status:"DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION",documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc},counts:{prior_providers:156,admitted:admissions.length,providers:totalProviders,entered:consumed.length,rejected:rejected.length,uninvoked:uninvoked.length,unresolved:unresolved.length,no_source_entry:notEntered.length,exclusions:ids.length,new_public_types:pool.counts.new_public_types,new_ordered_audits:pool.counts.new_ordered_audits},complete_batch:obs.complete_batch,execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},root_action_required:"Root alone reviews, publishes and adopts these derived immutable documents."};
}
