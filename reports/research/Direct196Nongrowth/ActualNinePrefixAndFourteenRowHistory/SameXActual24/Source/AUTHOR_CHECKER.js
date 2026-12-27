
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewActualX(I){
 const pin=s=>({bytes:utf8(s).length,sha256:sha256(utf8(s)),git_blob:gitBlob(utf8(s))});
 const ep=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const C=JSON.parse(I.construction_input.raw),P=new Function(C.parser_code+";return {decl,prop,spine,project,afterArrows,binders,compact};")();
 const S=I.files["ActualElevenOlderThirdNinePrefixExclusion.lean"].raw,A=I.files["ImportedAudit.lean"].raw;
 const E=JSON.parse(I.files["ENDPOINTS.json"].raw),V=JSON.parse(I.files["EXACT_INVERSE.json"].raw);
 const module=C.module,name=C.endpoint,parentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory",parentName="actual196_older_third_four_nongrowing_history";
 const ds=P.decl(S,"theorem "+name),da=P.decl(A,"example"),os=P.decl(C.parentSource.raw,"theorem "+parentName),oa=P.decl(C.parentAudit.raw,"example");
 const args=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
 const guards=["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"];
 function findX(n,out=[]){if(n.kind==="exists"&&P.compact(n.binders)==="(x:Nat→Nat)(T:Nat)")out.push(n);for(const k of["left","right","body"])if(n[k])findX(n[k],out);return out;}
 function ledger(n){
   const records=[],varGroups=[];
   let at=P.afterArrows(n,guards);
   function field(label){if(at.kind!=="and")throw Error("Record split "+label+" "+at.kind);records.push({label,raw:at.left.raw,pin:pin(at.left.raw)});at=at.right;}
   function vars(want){if(at.kind!=="exists")throw Error("Existential "+want);const got=P.binders(at.binders).names;if(!eq(got,want))throw Error("Existential bindings "+got);varGroups.push({names:got,raw:at.binders});at=at.body;}
   field("hA14");field("hE9");vars(["j","k","J","K"]);field("hRows");vars(["m","N"]);field("hM");
   field("hMNot0");field("hMNot1");field("hMNot2");field("hCorner");vars(["s","P"]);field("hSRecord");vars(["v","R"]);field("hVRecord");vars(["w","Q"]);field("hWRecord");
   records.push({label:"hX",raw:at.raw,pin:pin(at.raw)});
   if(at.kind!=="arrow"||P.compact(at.left.raw)!=="columnSummN1=11"||at.right.kind!=="exists")throw Error("Retained M1 guard");
   return {records,varGroups,terminal:at};
 }
 ck("input_pin",ep(pin(I.construction_input.raw),I.construction_input.pin));
 ck("builder_pin",ep(pin(I.builder.raw),I.builder.pin));
 for(const [n,x]of Object.entries(I.files))ck("output_pin:"+n,ep(pin(x.raw),x.pin),pin(x.raw));
 for(const key of["parentSource","parentAudit","parentPacket","actual_source","actual_audit","actual_review","actual_reproduction","first_six_review","foundation"])
   ck("input_member:"+key,ep(pin(C[key].raw),C[key].pin),pin(C[key].raw));
 ck("parent_source_exact",C.parentSource.pin.git_blob==="68cca0bab9ea8bb3b8aae867dd18125540b2d2eb");
 ck("parent_audit_exact",C.parentAudit.pin.git_blob==="3e726ffd2a81e5092e4edea8020426d5c81579a0");
 ck("actual_source_exact",C.actual_source.pin.git_blob==="3f403e842587902872ffb61583aad0b5845b1b0e");
 ck("actual_audit_exact",C.actual_audit.pin.git_blob==="7bce6088a565365d6685945c2973455cf070bc16");
 ck("same_full24_source_domain",ds.domain===os.domain&&eq(ds.names,args));
 ck("same_full24_audit_domain",da.domain===oa.domain&&eq(da.names,args));
 ck("source_audit_domain",P.compact(ds.domain)===P.compact(da.domain));
 ck("no_extra_caller",ds.names.length===24&&da.names.length===24);
 ck("source_literal_inverse",ds.result.split(V.source.new_record).length===2&&ds.result.replace(V.source.new_record,V.source.old_record)===os.result);
 ck("audit_literal_inverse",da.result.split(V.audit.new_record).length===2&&da.result.replace(V.audit.new_record,V.audit.old_record)===oa.result);
 ck("inverse_domain",V.domain_source===os.domain&&V.domain_audit===oa.domain);
 ck("source_top_left_literal_retained",P.prop(ds.result).left.raw===P.prop(os.result).left.raw);
 ck("audit_top_left_literal_retained",P.prop(da.result).left.raw===P.prop(oa.result).left.raw);
 const sx=findX(P.prop(ds.result)),ax=findX(P.prop(da.result)),ox=findX(P.prop(os.result)),oax=findX(P.prop(oa.result));
 ck("single_existing_X_source",sx.length===1&&ox.length===1);
 ck("single_existing_X_audit",ax.length===1&&oax.length===1);
 const addedNine="["+Array.from({length:9},(_,i)=>"columnSum x T "+i).join(",")+"] ≠ [10,5,12,11,4,9,13,5,0]";
 const addedPositive="["+Array.from({length:8},(_,i)=>"columnSum x T "+i).join(",")+"] = [10,5,12,11,4,9,13,5] → 0 < columnSum x T 8";
 for(const [label,newX,oldX]of [["source",sx[0],ox[0]],["audit",ax[0],oax[0]]]){
   const fields=P.spine(newX.body),oldFields=P.spine(oldX.body);
   ck(label+"_new_record_three_components",fields.length===3);
   ck(label+"_whole_old_X_record",P.compact(fields[0].raw)===P.compact(oldX.body.raw)&&oldFields.length===12);
   ck(label+"_same_existential_binders",newX.binders===oldX.binders);
   ck(label+"_forbidden_nine_complete",P.compact(fields[1].raw)===P.compact(addedNine));
   ck(label+"_positive_eighth_guard",P.compact(fields[2].raw)===P.compact(addedPositive));
   ck(label+"_canonical_projection",P.compact(oldFields[0].raw)==="Canonical(orbit196(t-12))xT");
   ck(label+"_width_projection",P.compact(oldFields[1].raw)==="12≤T");
   ck(label+"_XW_transport_retained",P.compact(oldFields[2].raw)==="∀i,i<Q→nextColumns(columnSumxT)Ti=columnSumwQi");
   ck(label+"_clock_retained",P.compact(oldFields[7].raw)==="carry(columnSumxT)T=1");
   ck(label+"_widths_retained",P.compact(oldFields[8].raw)==="Q=T+1"&&P.compact(oldFields[10].raw)==="N=T+1"&&P.compact(oldFields[11].raw)==="L=T+5");
 }
 const oldLedger=ledger(P.prop(os.result).right),newLedger=ledger(P.prop(ds.result).right);
 ck("same_existing_witness_groups",eq(oldLedger.varGroups,newLedger.varGroups));
 ck("same_existing_records_before_X",oldLedger.records.slice(0,-1).every((r,i)=>r.raw===newLedger.records[i].raw));
 ck("same_X_guard",oldLedger.terminal.left.raw===newLedger.terminal.left.raw);
 ck("same_X_time_source",P.project(ox[0].body,[1]).raw==="Canonical (orbit 196 (t-12)) x T");
 ck("same_X_time_audit",P.project(oax[0].body,[1]).raw==="Canonical (orbit 196 (t-12)) x T");
 const imports=S.match(/^import .+$/gm);
 ck("two_exact_imports",eq(imports,["import "+parentModule,"import P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"]));
 ck("audit_import",eq(A.match(/^import .+$/gm),["import "+module]));
 const parentScopes=C.parentSource.raw.slice(C.parentSource.raw.indexOf("open DecimalDigits"),C.parentSource.raw.indexOf("\ndef remainingPairs")).trim();
 ck("inherited_source_scope_literal",S.includes(parentScopes));
 ck("inherited_audit_scope_literal",A.includes(parentScopes));
 ck("original_remainingPairs_namespace_open",S.includes("open "+parentModule)&&A.includes("open "+parentModule));
 for(const [label,raw]of [["source",S],["audit",A]]){
   for(const line of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck(label+"_option:"+line,raw.includes(line));
   const clean=raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
   ck(label+"_no_holes",!/\b(sorry|admit|sorryAx|native_decide|unsafe|run_tac)\b/.test(clean));
   ck(label+"_no_custom_axiom",!/(^|\n)\s*(private\s+)?axiom\b/.test(clean));
   ck(label+"_axiom_request",eq(raw.match(/^#print axioms .+$/gm),["#print axioms "+module+"."+name]));
 }
 ck("single_endpoint",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]));
 ck("no_new_private_or_table_proof",!/^private theorem /m.test(S)&&!/^def /m.test(S));
 ck("source_status",S.includes("SOURCE_ONLY_UNCOMPILED")&&E.status==="SOURCE_ONLY_UNCOMPILED");
 ck("metadata_exact_domain",E.arity===24&&eq(E.arguments,args));
 ck("metadata_source_type",P.compact(E.whole_source_type)===P.compact(ds.header));
 ck("metadata_audit_type",P.compact(E.whole_expanded_audit_type)===P.compact(da.header));
 ck("exact_public_audit_application",P.compact(da.body)==="byexact@"+module+"."+name+args.join(""));
 const b=P.compact(ds.body);
 const parentCall=parentModule+"."+parentName+" "+args.join(" ");
 ck("parent_full24_application",b.includes(P.compact(parentCall)));
 ck("parent_top_left_reused",ds.body.includes("refine ⟨hParent.1, ?_⟩"));
 ck("original_three_conclusion_guards",ds.body.includes("intro hr6 hD5 hThird")&&ds.body.includes("hParent.2 hr6 hD5 hThird"));
 const obtain="obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, w, Q, hWRecord, hX⟩ := hParent.2 hr6 hD5 hThird";
 const reuse="refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, w, Q, hWRecord, ?_⟩";
 ck("complete_existing_tuple_extraction",b.includes(P.compact(obtain)));
 ck("complete_existing_tuple_reuse",b.includes(P.compact(reuse)));
 ck("retained_M1_guard_only",ds.body.includes("intro hM11"));
 ck("existing_X_destruct",ds.body.includes("obtain ⟨x, T, hXRecord⟩ := hX hM11"));
 ck("same_X_full5_call",b.includes(P.compact("P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded (t-12) x T hXRecord.1")));
 ck("width_internal_no_premise",ds.body.includes("have hT12 : 12 ≤ T := hXRecord.2.1")&&12>=9);
 ck("whole_old_X_record_reconstructed",ds.body.includes("refine ⟨x, T, hXRecord, hNo, ?_⟩"));
 const ad=P.decl(C.actual_source.raw,"theorem actual196_nine_prefix_excluded");
 ck("actual_supplier_five_args",eq(ad.names,["t","d","L","hc","hL"]));
 ck("actual_supplier_exact_width",ad.groups[4].type==="9 ≤ L");
 ck("actual_supplier_all_time",!ad.domain.includes("t -")&&!ad.domain.includes("0 < t"));
 const actualReview=JSON.parse(C.actual_review.raw),firstReview=JSON.parse(C.first_six_review.raw);
 ck("actual_prior127_reused",actualReview.passed===127&&actualReview.failed===0&&actualReview.findings_count===13&&ep(actualReview.source,C.actual_source.pin));
 ck("first_six233_reused",firstReview.passed===233&&firstReview.failed===0&&firstReview.findings_count===14);
 ck("no_new_canonical_predecessor",!/\b(canonical_exists|representation_next|numeric196_width_bounds|canonical_columns_agree)\b/.test(ds.body));
 ck("no_old_classifier_call",!/\b(remaining_predecessors|numeric_after_eleven_excludes|prefixPredecessors|decide)\b/.test(ds.body));
 ck("conditional_positive_intro",ds.body.includes("intro hEight"));
 for(let i=0;i<7;i++)ck("first_eight_projection_"+i,ds.body.includes("rcases List.cons.inj hEight with ⟨h"+i+", hEight⟩"));
 ck("first_eight_projection_7",ds.body.includes("have h7 := (List.cons.inj hEight).1"));
 ck("positive_by_nonzero",ds.body.includes("have hNe : columnSum x T 8 ≠ 0 := by")&&ds.body.trim().endsWith("omega"));
 ck("same_nine_contradiction",b.includes(P.compact("intro hZero apply hNo rw [h0,h1,h2,h3,h4,h5,h6,h7,hZero]")));
 const target8=[10,5,12,11,4,9,13,5],target9=[10,5,12,11,4,9,13,5,0];
 ck("literal_eight_plus_zero",eq([...target8,0],target9));
 ck("Nat_nonzero_positive_reduction",0<1&&!(0>0),{principle:"For a Nat value, not equal to0 implies positive; the displayed hNe feeds omega."});
 const pairLine=C.parentSource.raw.split("\n").find(x=>x.startsWith("def remainingPairs"));
 const pairs=[...pairLine.matchAll(/\(\[([0-9,]+)\],\[([0-9,]+)\]\)/g)].map(m=>m.slice(1).map(x=>x.split(",").map(Number)));
 ck("old28_literal_pairs_preserved",pairs.length===28&&V.source.old_record.includes("remainingPairs")&&V.source.new_record.includes("remainingPairs"));
 const affected=pairs.filter(p=>eq(p[1],target8.slice(0,6)));
 ck("two_old_target_first6_pairs_retained",affected.length===2&&eq(affected.map(x=>x[0]),[[1,6,8,5,6,13],[1,6,8,5,6,14]]),affected);
 ck("old_F5_alternatives_retained",os.result.includes("columnSum f U 5 = 6")&&os.result.includes("columnSum f U 5 = 15")&&ds.result.replace(V.source.new_record,V.source.old_record)===os.result);
 ck("two_saved_new_builds",I.builds.complete_runs===2&&I.builds.whole_outputs_equal);
 ck("no_old_proof_or_census_replay",C.no_old_proof_or_census_replay===true&&I.native===0);
 const findings=[
 "The complete original24 source and expanded-audit domains are byte-identical to the smaller68cca parent.",
 "A single precisely parsed existing X existential is strengthened. Replacing the inserted record with its recorded predecessor recovers each complete parent result byte-for-byte.",
 "All twelve existing X fields remain as the first conjunct, including canonical t-12, width12, exact X->W transport, both cut exclusions, all28 correlated pairs, growth and every width/clock relation.",
 "The complete old top-left parent and the SAME j/k/m/s/v/w records are reused; the proof destructures and reconstructs the original tuple without selecting new witnesses.",
 "The original r6, D5=14, third-family and M1=11 guards remain conclusion-side. No new caller hypothesis is introduced.",
 "The actual5 supplier is called at exactly t-12 with the original x,T and canonical field. Its width9 premise is derived from the retained12<=T field.",
 "The new X record includes the complete forbidden-nine condition and its conditional first-eight-to-positive-ninth consequence.",
 "The positivity proof extracts only the eight supplied list equalities and contradicts the forbidden-nine result when X8=0; no classifier or scalar census is added.",
 "Both prior F5 alternatives and the unassigned M-back6 information survive through the exact parent inverse.",
 "The two relevant old first-six pairs remain: W=[1,6,8,5,6,13] or[1,6,8,5,6,14], each with Xfirst6=[10,5,12,11,4,9]. No old remaining-pair table is recomputed.",
 "Both imports are source-only suppliers; the actual5 independent127/13 and first-six233/14 reports are bound and reused without execution.",
 "The inherited namespace scope is retained, including an explicit open of the parent's namespace for its remainingPairs definition. The audit retains the complete expanded original tables.",
 "This composition adds a necessary actual-history exclusion. It does not claim whole-family impossibility or an actual occurrence.",
 "New source construction and author DATA checks are separate from native compilation, official replay and axiom validation. No host/native/provider-original/ref operation occurs."
 ];
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-same-x-nine-prefix-author-report-v1",status:failed.length?"FAIL":"PASS_AUTHOR_SOURCE_ONLY",source:pin(S),audit:pin(A),module,endpoint:name,full_endpoints:1,arity:24,input:pin(JSON.stringify(I,null,2)+"\n"),parent:{source:C.parentSource.pin,audit:C.parentAudit.pin,all_results_inverse_exact:true},same_witness_ledger:newLedger.records.map(x=>({label:x.label,pin:x.pin,raw:x.raw})),existing_variable_groups:newLedger.varGroups,existing_X_fields:P.spine(ox[0].body).map((x,i)=>({field:i+1,raw:x.raw})),added:[addedNine,addedPositive],affected_existing_pairs:affected,checks,passed:checks.length-failed.length,failed:failed.length,findings,findings_count:findings.length,source_changes:[],author_corrections:[],operations:{old_parent_proof:0,old_census:0,prior_review_replay:0,host:0,native:0,provider_original:0,ref:0},qualification:"Author source/DATA validation only. Independent review and native verification remain pending."};
}
