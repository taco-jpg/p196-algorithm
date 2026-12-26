
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewRootSeventeenNineActual(input) {
  const checks=[]; const cache=new Map();
  const pin=s=>{if(cache.has(s))return cache.get(s); const b=utf8(s);const p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};cache.set(s,p);return p;};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error("Review check failed: "+id);};
  const eq=(id,a,b)=>check(id,a===b,{actual:typeof a==="string"?pin(a):a,expected:typeof b==="string"?pin(b):b});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const rawFile=(p,n)=>typeof p.files[n]==="string"?p.files[n]:p.files[n]?.content;
  const F=p=>Object.fromEntries(Object.keys(p.files).map(n=>[n,rawFile(p,n)]));
  const p=JSON.parse(input.targetRaw),parent=JSON.parse(input.parentRaw),physical=JSON.parse(input.physicalRaw);
  const f=F(p),pf=F(parent),gf=F(physical);
  const moduleName="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNine";
  const name="same_rows_five_four_five_repeat_zero_seventeen_nine", endpoint=moduleName+"."+name;
  const parentName="same_rows_five_four_five_repeat_zero_ten_seven", genericName="physical_seventeen_nine_incoming";
  const source=f["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNine.lean.txt"],audit=f["ImportedAudit.lean.txt"];
  const ps=pf["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.lean.txt"],gs=gf["ElevenFiveFourSeventeenNineIncoming.lean.txt"];
  const meta=JSON.parse(f["ENDPOINTS.json"]),I=JSON.parse(f["AUTHOR_INPUTS.json"]);
  const known=[
    [input.targetRaw,149678,"e9752e4f485ce68c458a10be41a30f557f8552414f75aac34073479761f6bce4","4e19d47630b4777e5952f551fe132d3ba68e8870"],
    [input.parentRaw,372163,"c2a02f169ff2c0eb8cf075252693884d13515ea571f02aa21c3ba7b95d0875be","41029ac9fad5a91dfc0f22b937578e682b6017d3"],
    [input.physicalRaw,58320,"cb0cfbc87b55efaaff9561f3e7b2f3668737c9d899de8dc68e1c1854e5ebbb4f","f41b957a980bb73f0c5fe7d83cc6920f712d55f0"]
  ];
  known.forEach(([s,bytes,sha,g],i)=>check("packet_identity_"+i,same(pin(s),{bytes,sha256:sha,git_blob:g}),pin(s)));
  check("ten_complete_payload_files",Object.keys(f).length===10,Object.keys(f));
  for(const [n,s]of Object.entries(f)){const d=p.files[n];check("file_descriptor_"+n,typeof s==="string"&&same(pin(s),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}),pin(s));}
  check("current_source_pin",same(pin(source),{bytes:10288,sha256:"edc7f19ba31021c7866b62d6bda62b8acafa13c49455cf30cf7c9dba2a85195e",git_blob:"d2c5204c4db6ac83d8576f64e3d4a76e4203d68b"}),pin(source));
  check("current_full1_audit_pin",same(pin(audit),{bytes:16536,sha256:"c1cf9eb63963bf9cad9d313016f4a07397b8ee0cd75b373cb3114716b2880ca6",git_blob:"4d374cef588de2eace35604a9992f258032f23e3"}),pin(audit));
  check("top_source_and_audit_descriptors",same(p.source,pin(source))&&same(p.audit,pin(audit)),{source:p.source,audit:p.audit});
  eq("module_binding",p.module,moduleName);
  check("one_endpoint_binding",same(p.endpoints,[endpoint])&&same(meta.endpoints,[endpoint])&&meta.module===moduleName,{packet:p.endpoints,metadata:meta.endpoints});
  eq("parent_source_independent_immutable_read",I.parent_source,ps);
  eq("parent_audit_independent_immutable_read",I.parent_audit,pf["ImportedAudit.lean.txt"]);
  eq("physical_source_independent_immutable_read",I.physical_source,gs);
  eq("physical_audit_independent_immutable_read",I.physical_audit,gf["ImportedAudit.lean.txt"]);
  eq("parent_expanded_example_exact",I.parent_example,parent.type_examples[0]);
  eq("physical_expanded_example_exact",I.physical_example,physical.type_examples[0]);
  eq("parent_audit_header_exact",I.parent_audit_header,parent.audit_header);
  check("dependency_locators_and_source_pins",p.dependencies.length===2&&p.dependencies[0].packet===pin(input.parentRaw).git_blob&&p.dependencies[1].packet===pin(input.physicalRaw).git_blob&&p.dependencies[0].source_sha256===pin(ps).sha256&&p.dependencies[1].source_sha256===pin(gs).sha256,p.dependencies);
  function splitDeclaration(s,marker){
    const at=s.indexOf(marker);if(at<0||s.indexOf(marker,at+marker.length)>=0)throw Error("Nonunique declaration marker "+marker);
    const start=at+marker.length;let depth=0,typeColon=-1;
    for(let i=start;i<s.length;i++){
      const c=s[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;
      if(depth<0)throw Error("Declaration delimiter underflow");
      if(depth===0&&typeColon<0&&c===":"&&s[i+1]!=="=")typeColon=i;
      if(depth===0&&typeColon>=0&&s.startsWith(":= by",i))return{start:at,binders:s.slice(start,typeColon),result:s.slice(typeColon+1,i).trim(),head:s.slice(at,i),proofStart:i+5};
    }throw Error("Missing full declaration boundary "+marker);
  }
  function outer(s){
    s=s.trim();if(s[0]!=="(")return s;let d=0;
    for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0)return i===s.length-1?s.slice(1,-1).trim():s;}
    throw Error("Unclosed outer group");
  }
  function peel(s){let t;while((t=outer(s))!==s)s=t;return s;}
  function splitAnd(s){
    s=peel(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s[i]==="∧")return[s.slice(0,i).trim(),s.slice(i+1).trim()];}
    throw Error("No outer conjunction");
  }
  function projection(s,path){for(const part of path)s=splitAnd(s)[part-1];return peel(s);}
  const d=splitDeclaration(source,"theorem "+name),pd=splitDeclaration(ps,"theorem "+parentName),gd=splitDeclaration(gs,"theorem "+genericName);
  const ad=splitDeclaration(meta.type_examples[0],"example"),pad=splitDeclaration(parent.type_examples[0],"example"),gad=splitDeclaration(physical.type_examples[0],"example");
  const [kept,added]=splitAnd(d.result),[keptFull,addedFull]=splitAnd(ad.result);
  eq("every_original_public_binder_exact",d.binders,pd.binders);
  eq("every_original_expanded_audit_binder_exact",ad.binders,pad.binders);
  eq("whole_parent_source_conclusion_exact",outer(kept),pd.result);
  eq("whole_parent_expanded_audit_conclusion_exact",outer(keptFull),pad.result);
  check("no_added_public_premise",!/\bhRoom\b|\bhESeventeen\b|\bhURNine\b/.test(d.binders),pin(d.binders));
  check("one_public_declaration_no_private_reproof",(source.match(/^theorem /gm)||[]).length===1&&!/^private theorem /m.test(source),{theorems:1,private_theorems:0});

  const addedCondition="    let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 →\n    let p := k+1\n    let r := p+1\n    u r=9 →\n    let b := r+1\n    e b=17 →\n    let c := b+1\n";
  function reindexResult(s){check("physical_result_leading_index_"+pin(s).sha256.slice(0,8),s.startsWith("let k := m+1\n"),pin(s));return s.slice("let k := m+1\n".length).replace(/^\s*/,"").replace(/\bk\b/g,"c").replace(/\bm\b/g,"b");}
  const newTail=reindexResult(gd.result),newFullTail=reindexResult(gad.result);
  const expectedAdded=addedCondition+"    "+newTail,expectedAddedFull=addedCondition+"    "+newFullTail;
  eq("added_full_generic_result_exact",outer(added),expectedAdded.trim());
  eq("added_expanded_generic_result_exact",outer(addedFull),expectedAddedFull.trim());
  eq("added_result_artifact_exact",f["ADDED_RESULT.lean.txt"],expectedAdded+"\n");
  eq("full_added_result_artifact_exact",f["FULL_ADDED_RESULT.lean.txt"],expectedAddedFull+"\n");
  eq("generic_result_already_fully_expanded",newTail,newFullTail);
  const parentScope=ps.slice(ps.indexOf("open DecimalDigits "),ps.indexOf("private theorem ",ps.indexOf("open DecimalDigits ")));
  const newScope=source.slice(source.indexOf("open DecimalDigits "),source.indexOf("theorem "+name));
  eq("complete_corrected_parent_namespace_scope_exact",newScope,parentScope);
  const requiredOpens=["ElevenSixFourteenSwappedRFiveFourFollowing","ElevenSixFourteenSwappedRFiveNineReturn","ElevenSixFourteenSwappedRNineRun","Q1127161716OrdinaryNinePrefix"];
  check("four_parent_profile_namespaces_present",requiredOpens.every(s=>newScope.includes("open P196.Direct196Nongrowth."+s+"\n")),requiredOpens);
  check("exact_two_direct_imports",same(source.match(/^import .+$/gm),["import "+parent.module,"import "+physical.module]),source.match(/^import .+$/gm));
  const comment="/-! Preserve the entire SAME offset-seven parent and continue its E=17/A=9\nbranch by the actual incoming theorem, with the original center supplying room. -/";
  const rebuiltSource="import "+parent.module+"\nimport "+physical.module+"\n\n"+comment+"\nnamespace "+moduleName+"\n"+parentScope+"theorem "+name+pd.binders+":\n    (\n"+pd.result+"\n    ) ∧\n    (\n"+expectedAdded+"\n    ) := by\n"+I.proof+"\nend "+moduleName+"\n\n#print axioms "+endpoint+"\n";
  eq("whole_source_independent_text_reconstruction",source,rebuiltSource);
  eq("proof_artifact_exact",f["PROOF.lean.txt"],I.proof);
  const callArgs="a e u A E L i ha he hu hAE hEL hag heg hae heu\n    hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
  const expectedExample="example"+pad.binders+":\n    (\n"+pad.result+"\n    ) ∧\n    (\n"+expectedAddedFull+"\n    ) := by\n  exact "+endpoint+" "+callArgs+"\n";
  eq("complete_imported_example_exact",meta.type_examples[0],expectedExample);
  eq("audit_header_exact_parent_module_substitution",meta.audit_header,parent.audit_header.replace(parent.module,moduleName));
  check("metadata_and_packet_full_examples_identical",same(meta.type_examples,p.type_examples)&&p.type_examples.length===1&&meta.audit_header===p.audit_header,{full_examples:1});
  eq("batched_audit_renderer",audit,meta.audit_header+meta.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n"+meta.audit_print_names.map(s=>"#print axioms "+s).join("\n")+"\n");
  eq("native_expected_audit_renderer",audit,p.audit_header+p.type_examples.join("\n")+"\n"+p.endpoints.map(s=>"#print axioms "+s).join("\n")+"\n");
  check("audit_layout_and_axiom_target",meta.audit_layout==="batched"&&same(meta.audit_print_names,[endpoint]),{layout:meta.audit_layout,prints:meta.audit_print_names});
  check("no_unexpanded_profiles_in_full_type",!/\b(FiveFollowingProfile|FiveFourNextProfile|FiveNineReturnProfile|NineRunState|OrdinaryNinePorts|OrdinaryNineStepProfile|NineRows|FollowingRows)\b/.test(ad.binders+ad.result),pin(ad.binders+ad.result));
  const center=projection(pd.result,[1,1,1,2]);
  const expectedCenter="let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 → k+1<A/2";
  eq("exact_parent_center_projection",norm(center),norm(expectedCenter));
  check("center_projection_used_with_same_guards",I.proof.includes("have hCenter := hParent.1.1.1.2 hQFour hQFive hQRepeat\n  change p<A/2 at hCenter"),center);
  const parentNew=projection(pd.result,[2]);
  const narrow="u b=9 ∧ T b=9 ∧ R b=9 ∧ Q b=0 ∧\n    carry u (L-(b+1))=1 ∧ carry T (L-(b+1))=1 ∧ carry R (L-(b+1))=1 ∧\n    carry u (b+1)=0 ∧ carry T (b+1)=0 ∧ carry R (b+1)=1";
  check("parent_current_narrow_ten_fields",parentNew.includes(narrow),pin(narrow));
  check("same_parent_incoming_branch_selected",I.proof.includes("have hIncoming := hParent.2 hQFour hQFive hQRepeat hURNine"),{guard:"Qj4,Qm5,Qk5,Ur9",projection:"2"});
  const wrap="carry e (E-b)=1 ∧ carry e (b+1)=1 ∧\n        a b=9 ∧ carry a (A-b)=1 ∧ carry a (A-(b+1))=1 ∧\n        carry a (b+1)=0 ∧ carry a (A-r)=0 ∧ carry a b=0 ∧ a r=7";
  check("parent_exceptional_e17_nine_fields",norm(parentNew).includes(norm("e b=17 ∧ "+wrap)),pin(wrap));
  check("only_e8_rejected_under_e17",I.proof.includes("rcases hSeven.2.2 with h | h\n    · have hEight := h.1\n      omega\n    · exact h.2")&&parentNew.includes("6≤e b ∧ e b≤17 ∧"),{outer_bounds:2,branches:[8,17],selected:17});
  const proofWrap=I.proof.slice(I.proof.indexOf("have hWrap :")+12,I.proof.indexOf(" := by",I.proof.indexOf("have hWrap :")));
  eq("exceptional_nine_field_projection_type",norm(proofWrap),norm(wrap));
  const parentCall="ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven."+parentName+"\n      a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
  check("old_parent_called_once_original_arguments",I.proof.includes(parentCall)&&(I.proof.match(new RegExp(parentName,"g"))||[]).length===1,parentCall);
  check("whole_parent_returned_before_refinement",I.proof.includes("refine ⟨hParent,?_⟩"),{first_conjunct:"hParent"});
  check("same_index_chain_and_conclusion_guards",I.proof.includes("let j := (i+1)+1\n  let m := j+1\n  let k := m+1\n  let p := k+1\n  let r := p+1\n  let b := r+1")&&I.proof.includes("change Q j=4 → Q m=5 → Q k=5 → u r=9 → e b=17 → _"),{j:"i+2",m:"i+3",k:"i+4",p:"i+5",r:"i+6",b:"i+7",c:"i+8"});

  check("room_proof_uses_only_retained_center_and_natural_offset",I.proof.includes("have hPBound : 2≤p := by dsimp [p,k,m,j]; omega\n  have hRoom : b+1<A := by dsimp [b,r]; omega"),{p:"i+5 >= 5",center:"p < floor(A/2)",consequence:"A >= 2p+2 >= p+4 > p+3 = b+1"});
  const genericPremises="(hRoom : m+1<A)\n    (hEPrevious : e m=17) (hEPreviousBack : carry e (E-m)=1)\n    (hELow : carry e (m+1)=1)\n    (hAPrevious : a m=9) (hAPreviousBack : carry a (A-m)=1)\n    (hABack : carry a (A-(m+1))=1) (hALow : carry a (m+1)=0)\n    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)\n    (hTL : carry (nextColumns u L) (m+1)=0)\n    (hTB : carry (nextColumns u L) (L-(m+1))=1)\n    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)\n    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1)";
  eq("generic_all_14_specialized_premises_exact",norm(gd.binders.slice(gd.binders.indexOf("(hRoom"))),norm(genericPremises));
  const exactCall="exact ElevenFiveFourSeventeenNineIncoming.physical_seventeen_nine_incoming\n    a e u A E L b ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom\n    hESeventeen hEBackB hELowC hAB hABackB hABackC hALowC\n    hULowC hUBackC hTLowC hTBackC hRLowC hRBackC";
  check("single_generic_call_exact_argument_order",I.proof.includes(exactCall)&&(I.proof.match(/physical_seventeen_nine_incoming/g)||[]).length===1,exactCall);
  check("actual_narrow_tuple_extracted_in_order",I.proof.includes("obtain ⟨_hUB,_hTB,_hRB,_hQB,hUBackC,hTBackC,hRBackC,\n    hULowC,hTLowC,hRLowC⟩ := hNarrow"),{current:[9,9,9,0],inner_back:[1,1,1],next_low:[0,0,1]});
  check("actual_exceptional_tuple_extracted_in_order",I.proof.includes("obtain ⟨hEBackB,hELowC,hAB,hABackB,hABackC,hALowC,\n    _hAOldBack,_hALowB,_hAR⟩ := hWrap"),{used_E:[1,1],used_A:[9,1,1,0],retained_old_A:[0,0,7]});
  check("both_successor_families_kept_exact",newTail.includes("(u c=9 ∧ e c=1 ∧ a c=11 ∧ carry u (c+1)=0)")&&newTail.includes("(u c=14 ∧ e c=6 ∧ a c=16 ∧ carry u (c+1)=1)"),{families:[[9,1,11,0],[14,6,16,1]]});
  check("no_new_witness_or_reselection",!/\b(?:choose|Classical\.choose|Nat\.find|Exists\.choose)\b|⟨\s*fun/.test(I.proof)&&!/\b∃/.test(expectedAdded),{same_rows:["a","e","u"],same_widths:["A","E","L"],same_origin:"i"});
  const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("protected_source_guard",!/\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac|elab|syntax|macro)\b|#eval/.test(clean),{escapes:false});
  check("no_unsupported_tactics_introduced",!/\b(?:by_contra|aesop|norm_num|interval_cases)\b/.test(clean),{proof_tactics:"have/refine/let/change/intro/clear/obtain/rcases/omega/exact/dsimp"});
  check("fixed_options_preserved",source.includes("set_option maxHeartbeats 4000000\n")&&source.includes("set_option maxRecDepth 100000\n")&&source.includes("set_option autoImplicit false\n")&&source.includes("set_option Elab.async false\n"),{maxHeartbeats:4000000,maxRecDepth:100000});
  for(const [label,s]of [["source",source],["audit",audit]]){
    let stack=[];const close={")":"(","]":"[","}":"{","⟩":"⟨"};let ok=true;
    for(const c of s){if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==close[c]){ok=false;break;}}}
    check("balanced_delimiters_"+label,ok&&stack.length===0,{remaining:stack.length});
    check("one_terminal_lf_"+label,s.endsWith("\n")&&!s.endsWith("\n\n"),pin(s));
  }
  check("author_native_count_zero",p.native_executions===0,{native_executions:p.native_executions,status:p.status});
  check("no_global_P196_claim",p.global_P196_claim===false,{global_P196_claim:p.global_P196_claim});
  const findings=[
    {id:"whole_parent",finding:"The exact corrected 41029 source conclusion is the first conjunct. Its complete expanded audit conclusion and all original public binders remain byte-identical.",evidence:{source_parent_result:pin(pd.result),audit_parent_result:pin(pad.result)}},
    {id:"conditional_scope",finding:"Q_j=4, Q_m=5, Q_k=5, U_r=9 and E_b=17 occur only in the appended implication. The public caller gains no premise and every other parent arm survives."},
    {id:"same_rows_indices",finding:"The same a,e,u,A,E,L,i are passed unchanged. j=i+2,m=i+3,k=i+4,p=i+5,r=i+6,b=i+7,c=i+8; no history or exit is chosen."},
    {id:"center_projection",finding:"The concrete conjunction tree makes hParent.1.1.1.2 exactly the prior Q4/5/5 center consequence k+1<A/2. Its local p abbreviation is definitionally equal to k+1.",projection:center},
    {id:"derived_room",finding:"For natural A,p, p<A/2 implies 2p+2<=A. Since p=i+5>=2, p+3<2p+2<=A. As b+1=p+3, the required generic room b+1<A follows internally; there is no new width assumption."},
    {id:"same_parent_narrow",finding:"hParent.2 under the same four guards gives the exact current b row U/T/R=9,Q=0 and the three reflected c cuts1 with low c cuts(0,0,1). The ten-field destructuring matches the source order."},
    {id:"exceptional_selection",finding:"hSeven has two leading bounds followed by the E8/E17 disjunction. Under E_b=17, only E8 is contradictory; the E17 tail retains all nine actual E/A facts."},
    {id:"a_inner_is_essential",finding:"The call retains A_b=9, A-back_b=1 and A-back_c=1 together with A-low_c=0. It does not replace the actual inner A carry by a free bit or omit it."},
    {id:"clock_identity",finding:"The original U,T,R nongrowth equalities and complete A/E growth agreements are passed directly to the generic theorem. T=nextColumns u L and R=nextColumns T L use the same width L."},
    {id:"generic_argument_order",finding:"All fourteen specialized generic premises match the actual extracted hypotheses in order, including U low/back (0,1), T low/back (0,1), R low/back (1,1) at c."},
    {id:"exact_return_shape",finding:"The appended result is the entire generic result after the capture-free fixed substitutions m->b,k->c. Both compact source and expanded audit use that exact result."},
    {id:"two_surviving_families",finding:"The U9/E1/A11 arm with next U-low0 and U14/E6/A16 arm with next U-low1 both remain. Common T/R9,Q0, all three following reflected cuts1, E-back0/E-next-low0 and A-back1/A-next-low1 remain correlated."},
    {id:"scope_repair_preserved",finding:"All four corrected parent profile namespace opens are copied from its source scope. The new source does not use the audit header as a replacement for the source namespace environment."},
    {id:"expanded_full1",finding:"The single imported audit retains every expanded parent predicate, including the hProfile binder, and expands the added physical return literally. Both metadata audit renderings reproduce the exact 16536-byte file."},
    {id:"no_new_arithmetic_implementation",finding:"The wrapper contains one call to the parent and one call to the generic theorem. It introduces no private arithmetic proof, enumeration, global orbit assertion or native execution."},
    {id:"validation_limit",finding:"This is an independent static byte/API/mathematical review. The source and its two referenced dependency interfaces were read from exact immutable packets. No Lean/checker/compiler/provider intake or accepted-dependency execution occurred; compilation, runtime performance and canonical acceptance are not certified."}
  ];
  return {schema:"p196.support.independent_source_review.v1",status:"PASS_SOURCE_API_MATH_ONLY_NOT_NATIVE",reviewer:"/root/support_witness_lean",source_author:p.source_author,
    module:moduleName,endpoints:[endpoint],scope:"Whole-parent SAME-row E17/A9 composition; dependency proof reviews are not duplicated.",
    packet:pin(input.targetRaw),source:pin(source),audit:pin(audit),dependencies:[{packet:pin(input.parentRaw),module:parent.module,source:pin(ps),audit:pin(pf["ImportedAudit.lean.txt"])},{packet:pin(input.physicalRaw),module:physical.module,source:pin(gs),audit:pin(gf["ImportedAudit.lean.txt"])}],
    checks_passed:checks.length,checks,mathematical_findings:findings.length,findings,
    full_public_statement:d.head,full_imported_example:meta.type_examples[0],
    correction_requested:false,native_executions:0,old_native_executions:0,provider_acquisitions:0,ref_mutations:0,
    execution:{method:"Standalone JavaScript byte/text/structure checks executed in functions; author checker inspected but not executed.",compiler_claim:false},
    permissions:{activation_owner:"/root",private_lease:"expired; no live claim asserted"}};
}
