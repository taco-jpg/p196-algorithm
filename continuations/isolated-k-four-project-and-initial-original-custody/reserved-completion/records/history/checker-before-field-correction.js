'use strict';
const H=(function(){

function utf8(s){const out=new Uint8Array(s.length*3);let p=0;for(const c of s){let n=c.codePointAt(0);if(n<128)out[p++]=n;else if(n<2048){out[p++]=192|(n>>6);out[p++]=128|(n&63);}else if(n<65536){out[p++]=224|(n>>12);out[p++]=128|((n>>6)&63);out[p++]=128|(n&63);}else{out[p++]=240|(n>>18);out[p++]=128|((n>>12)&63);out[p++]=128|((n>>6)&63);out[p++]=128|(n&63);}}return out.slice(0,p);}
function padded(s){const bits=s.length*8,a=new Uint8Array(Math.ceil((s.length+9)/64)*64);a.set(s);a[s.length]=128;const hi=Math.floor(bits/4294967296),lo=bits>>>0;for(let i=0;i<4;i++){a[a.length-8+i]=(hi>>>((3-i)*8))&255;a[a.length-4+i]=(lo>>>((3-i)*8))&255;}return a;}
function hex(x){return (x>>>0).toString(16).padStart(8,'0');}
function sha256(s){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(s);const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let q=0;q<a.length;q+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[q+j*4]<<24)|(a[q+j*4+1]<<16)|(a[q+j*4+2]<<8)|a[q+j*4+3];for(let j=16;j<64;j++){let x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}let [aa,b,c,d,e,f,g,h]=H;for(let j=0;j<64;j++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[j]+w[j])|0,t2=((rr(aa,2)^rr(aa,13)^rr(aa,22))+((aa&b)^(aa&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=aa;aa=(t1+t2)|0;}const z=[aa,b,c,d,e,f,g,h];for(let j=0;j<8;j++)H[j]=(H[j]+z[j])|0;}return H.map(hex).join('');}
function sha1(s){const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],a=padded(s),rl=(x,n)=>(x<<n)|(x>>>(32-n));for(let q=0;q<a.length;q+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[q+j*4]<<24)|(a[q+j*4+1]<<16)|(a[q+j*4+2]<<8)|a[q+j*4+3];for(let j=16;j<80;j++)w[j]=rl(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let [aa,b,c,d,e]=H;for(let j=0;j<80;j++){const f=j<20?((b&c)|(~b&d)):j<40?(b^c^d):j<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rl(aa,5)+f+e+k+w[j])|0;e=d;d=c;c=rl(b,30);b=aa;aa=t;}const z=[aa,b,c,d,e];for(let j=0;j<5;j++)H[j]=(H[j]+z[j])|0;}return H.map(hex).join('');}
function identity(s){const n=s.length,h=utf8('blob '+n+'\0'),full=new Uint8Array(h.length+n);full.set(h);full.set(s,h.length);return {bytes:n,sha256:sha256(s),git_blob:sha1(full)};}
function pin(s){return identity(utf8(s));}
return {utf8,sha256,sha1,identity,pin};
})();
const PINS={"C30-before":{"bytes":12479095,"sha256":"f5614c0ac5150cda8382ad8852e43d52332ddbaabb653888f395786dad0a0612","git_blob":"eab202b786ed2295da114eeb9c1b71db59922081"},"C30-after":{"bytes":12479095,"sha256":"e225a829ac026f9ff8f390d54818916262242bfadd8c670fb098498debf56c49","git_blob":"1c38685af9a171e1a290e4d3948abcf17f37a75f"},"contract-before":{"bytes":11594,"sha256":"f40f7e0de567d4731c10af9699d9da120af4a7bfa8166ae09a3632e7f2ec3a0a","git_blob":"3ca05111583315310b419a8baea78c8f2512f8d1"},"contract-after":{"bytes":16276,"sha256":"1027729f2ed2e27272832c23f2cc149a53bafe03b50c7a66ecc905b6e98b05db","git_blob":"e12af44ccde8ad1467c9ef5182a9369336328502"},"partition-before":{"bytes":10622,"sha256":"558e9946fb1bed557b04ceccde00ce70802ac5673b00fa9797e258b0cca56a88","git_blob":"5c4ac57e431b5392b3fd1f8dcd48c87b91b26615"},"partition-after":{"bytes":12872,"sha256":"e8ce9412de420b5c46e5ace04c0241e726516661ed5be36895eb7fd5499c815f","git_blob":"e2811946e58797cbf214c905618992aca431f446"},"binder-before":{"bytes":21497,"sha256":"55754ca099cb7f6004f9a851ffc74ec3c7f56f8279639a8853cae0c807d6ad66","git_blob":"cd8db24a7bbf2c55f431f0f9394e217bfb6ec77b"},"binder-after":{"bytes":21497,"sha256":"76182455b96c69aa312eb36bf85a47608c9a860b20802426fefcaf186aff9a14","git_blob":"c95e192bbf114956e4ce32770215c9ff78c8fad1"},"plan-before":{"bytes":514852,"sha256":"2ec76bbddaecbfbb5e80ad0582e3b1198a24b9e647fe3cc54aa535b07e17824c","git_blob":"1fc9499a7b1342e31709502ba5c1cd149342c854"},"plan-after":{"bytes":529766,"sha256":"41ca6fbe02fb4ffd0a7ff063ac439f616f63b33ec83822fd2095264fe6b10b09","git_blob":"314b587dbec2c5f9d7c65d2c6f61f3016f5b63b1"},"DATA-before":{"bytes":349230,"sha256":"c38706bb50db55de989aed121d0f1ba4ade27ba96c14905260829d2f4d874592","git_blob":"5ef77867c917e644ced5ef28981ccec082103dad"},"DATA-after":{"bytes":357211,"sha256":"9f1a435ef1b05567cc12b6789b7444153b37c35489f9dc61306e5ff7ee4d241f","git_blob":"1585ce7d44f85cfdeb34b32fbc62576d54cd1964"},"docs":{"bytes":964714,"sha256":"3a0fcd6919a5713a4652d8671ccb73e61efc404e9bc182d594b1b31901fc789c","git_blob":"a1afcfb60f7c62edda2c54f20f2b457104fe3038"},"normalized":{"bytes":81680,"sha256":"aa3c36ad3826dc84f7450e03271866a386e10d9939dde0d6797d17dba285cf1d","git_blob":"687adc937576f48a72866bfb631e1f3f15a74307"},"values":{"bytes":668,"sha256":"375270f21fd1fe14c584500e2dd9e18da8efe331fab0485633a0871be0ad6f37","git_blob":"1c6516f32bea3563904029d3a6684cf40dcb6677"},"fixtures":{"bytes":16599,"sha256":"ae264e6ea33e8a531ff0614d006cd24826d042802e859fa159599b7d3240a452","git_blob":"fecf7783407bbbf880d942e63420afcc0adfb452"},"fixture-result":{"bytes":22422,"sha256":"71b609d5e83bf9eb8ec3661dfa79d3b8b4cb2f8f1110af3475e9769e04583c7c","git_blob":"87d4b1952e1d961734bd893f296fc5f68e2574f2"},"manifest":{"bytes":6611,"sha256":"037053d144711776d4120d89625f8b383dde5c44a7b0b3ddc2be23dcd125fcb5","git_blob":"db122020513867fac7f7f479fb82c599fbed22db"},"parts-before":{"bytes":2556,"sha256":"8d95c5a390adaa8077e37eab630d886395a3a5d0cb25e98605d33ba77226495a","git_blob":"4878c1d4e7e5464dc7f752ba3535e18fb9f82037"},"parts-after":{"bytes":2556,"sha256":"2707a40d4efa39fc384e8eb89b7237625054e3e13cc4aacf9300e07ba1be02f5","git_blob":"6c4a331e741d5a480f3cf8beff60195a893d2474"},"local-carrier-proof":{"bytes":5927,"sha256":"213d6ef778207bc82598891b02a7052610a57dc8b9f93cc7d55751aeadff489e","git_blob":"046260f683cfd9f019279db2c3fcf96b91ac5d24"},"current-native-contract":{"bytes":42386,"sha256":"76156bd513606fc15d49530e6981188d29863652df1a248acaff16a549456fa7","git_blob":"75112517adc011f93d2d53332a78b6df445a4519"},"current-native-request":{"bytes":15082,"sha256":"561a0d50af4b4f1a9ad5cecde2c7a3f3458072c464dd6762d8ff9f8103373e4c","git_blob":"442aa46c37258beecc6a8cb2de80e9dbc9761deb"},"current-native-exporter":{"bytes":83620,"sha256":"1d9414fbc9701ce9c90fe1dd158f5a243924ade7d3eb3283379fd34cc4c84655","git_blob":"f2358e0541f46fbb2b971966cd8dc3612cdca949"}};

function check(bodies){
 const checks=[];function ok(v,n){if(!v)throw new Error(n);checks.push(n);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ok(same(Object.keys(bodies).sort(),Object.keys(PINS).sort()),"exact role domain");
 for(const [name,pin] of Object.entries(PINS)){const raw=bodies[name];ok(typeof raw==="string",name+": complete text");const q=H.pin(raw);ok(q.bytes===pin.bytes&&q.sha256===pin.sha256&&q.git_blob===pin.git_blob,name+": complete identity");}
 const read=k=>JSON.parse(bodies[k]),p=read("plan-after"),bp=read("plan-before"),d=read("DATA-after"),bd=read("DATA-before"),c=read("contract-after"),bc=read("contract-before"),part=read("partition-after"),bpart=read("partition-before"),m=read("manifest"),v=read("values");
 const C=read("C30-before");
 ok(C.components.length===1&&C.components[0].entries.length===14896,"exact14896 C30 rows");
 ok(same(C.components[0].source,m.selected.current_C30_carrier),"exact8ae carrier");
 ok(C.counts.required_native31_entries===8&&C.current_preparation_append.predecessor_counts.required_native31_entries===8,"both old expectation8 fields");
 C.counts.required_native31_entries=7;C.instantiation_only.native31_component=C.instantiation_only.native31_component.replace("genuine eight-entry","genuine seven-entry");
 ok(JSON.stringify(C)+"\n"===bodies["C30-after"],"only two current C30 fields changed");
 ok(C.counts.actual_native31_entries===null&&C.counts.expected_combined_entries===null,"C30 actuals null");
 ok(p.parts.length===51&&bp.parts.length===51,"same51 parts");
 for(let i=0;i<51;i++)ok(same(p.parts[i],i===28?PINS["C30-after"]:bp.parts[i]),"part"+i+" exact");
 for(const k of Object.keys(bp))if(!["parts","final_reserved_component_completion","current_DATA_attachment"].includes(k))ok(same(bp[k],p[k]),"unchanged plan/"+k);
 ok(same(p.reserved_source_correction.preserved_predecessor_reserved_context.reserved_components,bp.final_reserved_component_completion),"old reserved context complete");
 ok(same(p.reserved_source_correction.preserved_predecessor_reserved_context.current_DATA_attachment,bp.current_DATA_attachment),"old plan attachment complete");
 for(const k of Object.keys(bd))if(!["source_plan","request_template","final_instantiation","current_DATA_attachment"].includes(k))ok(same(bd[k],d[k]),"unchanged DATA/"+k);
 ok(same(d.preserved_pre_reserved_source_correction_final_instantiation,bd.final_instantiation),"old final instantiation complete");
 ok(same(d.preserved_pre_reserved_source_correction_current_DATA_attachment,bd.current_DATA_attachment),"old DATA attachment complete");
 ok(same(d.current_DATA_attachment,p.current_DATA_attachment),"operative plan/DATA attachment joins");
 ok(same(d.source_plan,PINS["plan-after"])&&same(d.request_template.plan,PINS["plan-after"]),"both plan selectors");
 const oldInputs=bd.request_template.inputs,newInputs=d.request_template.inputs;
 ok(Object.keys(oldInputs).length===186&&Object.keys(newInputs).length===188,"186 old plus2 aliases");
 for(const [k,value] of Object.entries(oldInputs))ok(same(value,newInputs[k]),"literal input/"+k);
 for(const pin of [PINS["C30-after"],PINS["plan-after"]])ok(same(newInputs[pin.git_blob],{file:"objects/"+pin.git_blob+".json",identity:pin}),"new alias/"+pin.git_blob);
 for(const k of Object.keys(bd.request_template))if(!["inputs","plan"].includes(k))ok(same(bd.request_template[k],d.request_template[k]),"unchanged request/"+k);
 const desc=Object.values(newInputs),sum=desc.reduce((n,x)=>n+x.identity.bytes,0),max=Math.max(...desc.map(x=>x.identity.bytes));
 ok(sum===184300571&&max===31124752,"complete declared byte measurement");
 ok(sum<335544320&&max<33554432&&desc.length<=256,"measured preparation under existing worker caps");
 ok(d.final_instantiation.current_complete_preparation.parts===51&&d.final_instantiation.current_complete_preparation.components===52,"same component domain");
 ok(d.final_instantiation.current_complete_preparation.contexts===25&&d.final_instantiation.current_complete_preparation.implicit_preimages===222,"same context and implicit domain");
 ok(d.final_instantiation.current_complete_preparation.complete_final_fit===null,"final fit null");

 ok(same(c.allowed_value_substitutions,bc.allowed_value_substitutions),"all fourteen original obligations literal");
 ok(same(c.fixed_expected_metadata,bc.fixed_expected_metadata),"frozen7492/8181/8185 metadata literal");
 ok(Object.keys(v.values).length===14&&Object.values(v.values).every(x=>x===null),"fourteen actual values null");
 for(const x of c.allowed_value_substitutions)ok(x.actual_value===null&&x.template_literal==="null","unbound value/"+x.field);
 for(const k of ["actual_native_values","actual_instantiated_after","actual_pending_document_adoption","actual_accounting","actual_Final11","actual_publication"])ok(c[k]===null,"null contract/"+k);
 ok(c.fixed_expected_metadata.required_fresh_official_replays===7492&&c.fixed_expected_metadata.accepted_unchanged_count_required===0,"fresh replay and zero inherited credit");
 ok(c.fixed_expected_metadata.expected_native_package_outputs===7,"seven outputs required");
 ok(m.exact_native_output_expectation.outputs===7&&m.exact_native_output_expectation.additions===4&&m.exact_native_output_expectation.replacements===3&&m.exact_native_output_expectation.deletions===0,"7 outputs4A3M0D");
 ok(new Set(m.exact_native_output_expectation.ordered_paths).size===7,"seven distinct output paths");
 ok(c.current_native_interfaces.continuation_producer_SOURCE.git_blob==="20fd6112ccc22dc8e3d0f90e7a6dd5fa9e3f20f7","current producer selector");
 ok(c.current_native_interfaces.continuation_consumer_SOURCE.git_blob==="ea426524071f6cbbca2d360de7fc826bffd3905d","current consumer selector");
 for(const [field,role] of [["consumer_runtime_contract","current-native-contract"],["consumer_request_template","current-native-request"],["consumer_exporter","current-native-exporter"]])ok(same(c.current_native_interfaces[field],PINS[role]),"current interface/"+field);
 ok(same(c.preserved_predecessor_current_native_interfaces,bc.current_native_interfaces),"old interface history literal");
 ok(c.newer_live_documents_preserved.commit==="50e559037ac17fb49343a0d35ec6447c672e143e"&&c.newer_live_documents_preserved.canonical_mutations===0,"Main37 current document boundary");
 ok(c.newer_live_documents_preserved.unchanged_newer_document_bodies["docs/OPEN_PROBLEMS.md"].git_blob==="c52d9546bda84576098cb12a1fb9c878e5fb1325","current OPEN_PROBLEMS");
 ok(c.newer_live_documents_preserved.unchanged_newer_document_bodies["docs/CURRENT_STATE.md"].git_blob==="9549f72445787001a264d275b1cc555ac6994553","current CURRENT_STATE");
 ok(read("docs").files.length===16&&read("normalized").components[0].entries.length===16,"sixteen complete docs rows");
 ok(read("normalized").counts.additions===0&&read("normalized").counts.deletions===0,"same docs operations");
 ok(m.docs32_change_scope.only_three_pending_physical_paths.length===3&&m.docs32_change_scope.actual_fields_bound===0,"three pending paths no materialization");
 const strip=s=>s.replace(/const FIXED = \{[\s\S]*?\n\};/,"const FIXED = <IDENTITY_LITERALS_ONLY>;");
 ok(strip(bodies["binder-before"])===strip(bodies["binder-after"]),"all binder functions and limits literal");
 const api=new Function(bodies["binder-after"])();
 for(const [field,role] of [["docs","docs"],["normalized","normalized"],["contract","contract-after"],["partition","partition-after"]])ok(same(api.policy.fixed_inputs[field],PINS[role]),"operative fixed input/"+field);
 ok(same(part.source_assignment,bpart.source_assignment)&&same(part.capacity,bpart.capacity),"historical local partition behavior and limits literal");
 ok(part.current_accounting_source_selection.scope==="SEPARATE_DOCS32_LOCAL_CONTAINER_WITH_CURRENT_C30_PRESERVED","explicit local carrier scope");
 ok(p.final_reserved_component_completion.documentation32.combined_with_component30_source_index===false&&p.final_reserved_component_completion.documentation32.source_index_pointer===null,"no historical carrier transfer");
 ok(same(p.final_reserved_component_completion.documentation32.preserved_template,PINS.normalized)&&same(p.final_reserved_component_completion.documentation32.deferred_accounting_template,PINS.normalized),"current docs templates");
 ok(same(p.final_reserved_component_completion.documentation32.instantiation_contract,PINS["contract-after"]),"current reserved docs contract");
 const f=read("fixture-result");
 ok(f.status==="SYNTHETIC_DATA_FIXTURES_PASSED"&&f.case_count===23&&f.check_count===213,"actual unchanged synthetic23/213 result");
 ok(f.real_runtime_fields_bound===0&&!f.native_or_worker_execution&&!f.canonical_write&&!f.original_acquisition&&!f.ref_mutation,"fixture acceptance scope");
 const local=read("local-carrier-proof");
 ok(local.part_count===15&&local.whole_reconstructed_and_hashed&&!local.whole_GET_performed,"all15 local carrier parts and whole");
 ok(local.whole.bytes===14548376&&local.whole.bytes<16777216&&local.selected_local_envelope_bytes===13583662,"local template measured fit only");
 for(const k of ["native31_component","native31_correspondence","docs32_component","docs32_correspondence","final_plan","actual_INPUT","actual_authority","actual_worker_result","actual_final_size_admission"])ok(d.final_instantiation[k]===null,"unbound DATA/"+k);
 return {schema:"p196.reserved-source.exact-check-result.v1",status:"PASS_SOURCE_PREPARATION",check_count:checks.length,checks,preparation_measurement:{parts:51,components:52,aliases:188,declared_input_bytes:sum,maximum_input_bytes:max,contexts:25,implicit_preimages:222,complete_final_fit:null},actual_native_values:null,actual_runtime:null,actual_authority:null};
}
return Object.freeze({check});
