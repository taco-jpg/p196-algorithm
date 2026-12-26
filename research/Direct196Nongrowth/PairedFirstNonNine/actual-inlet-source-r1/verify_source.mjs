
function utf8(s){let n=0;for(const c of s){const x=c.codePointAt(0);n+=x<128?1:x<2048?2:x<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const x=c.codePointAt(0);if(x<128)a[i++]=x;else if(x<2048){a[i++]=192|(x>>6);a[i++]=128|(x&63);}else if(x<65536){a[i++]=224|(x>>12);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}else{a[i++]=240|(x>>18);a[i++]=128|((x>>12)&63);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(s){const a=utf8(s);return{bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function build(c) {
  const added=c.original_added_conclusion.replace(c.original_new_consequence,"("+c.original_new_consequence+") ∧\n            ("+c.new_consequence+")");
  const expandedAdded=c.original_expanded_added_conclusion.replace(c.original_expanded_new_consequence,"("+c.original_expanded_new_consequence+") ∧\n            ("+c.expanded_new_consequence+")");
  const goal="    (\n"+c.retained_parent_goal+"\n    ) ∧ (\n"+added+"\n    )";
  const expandedGoal="    (\n"+c.retained_expanded_parent_goal+"\n    ) ∧ (\n"+expandedAdded+"\n    )";
  const example="example\n"+c.original_public_arguments+" :\n"+expandedGoal+" := by\n  exact "+c.endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
  const source=c.header+c.copied_helpers+"theorem "+c.theorem+"\n"+c.original_public_arguments+" :\n"+goal+" := by\n"+c.proof+"\n#print axioms "+c.theorem+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+example+"\n#print axioms "+c.endpoint+"\n";
  return {source,audit,goal,expandedGoal,example,added,expandedAdded};
}

function verifyBase(files) {
  const results=[];
  const record=(name,value,details={})=>{results.push({name,pass:!!value,...details});if(!value)throw Error("Actual author static check failed: "+name);};
  const c=JSON.parse(files["CONSTRUCTION.json"]),m=JSON.parse(files["ENDPOINTS.json"]),provenance=JSON.parse(files["PROVENANCE.json"]);
  const source=files["ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedFirstExit.lean.txt"],audit=files["ImportedAudit.lean.txt"];
  const built=build(c);
  record("source_exact_reproduction",source===built.source);
  record("audit_exact_reproduction",audit===built.audit);
  record("source_pin",canon(pin(source))===canon(c.source),{actual:pin(source)});
  record("audit_pin",canon(pin(audit))===canon(c.audit),{actual:pin(audit)});
  record("full1_metadata_endpoint",m.endpoints.length===1&&m.endpoints[0]===c.endpoint);
  record("full1_metadata_example",m.type_examples.length===1&&m.type_examples[0]===built.example);
  record("metadata_source_pin",canon(m.source)===canon(c.source));
  record("metadata_audit_pin",canon(m.audit)===canon(c.audit));
  record("original_13_argument_count",m.argument_counts[0]===13&&"t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal".split(" ").length===13);
  const old=files["context/OriginalInlet.lean.txt"],oldAudit=files["context/OriginalInlet.ImportedAudit.lean.txt"];
  const oldName=old.match(/^theorem (actual196_[A-Za-z0-9_]+)/m)[1];
  const oldArgsStart=old.indexOf("theorem "+oldName+"\n")+("theorem "+oldName+"\n").length;
  record("literal_original_public_arguments",old.slice(oldArgsStart,oldArgsStart+c.original_public_arguments.length)===c.original_public_arguments);
  const oldGoalStart=oldArgsStart+c.original_public_arguments.length+" :\n".length;
  const oldGoal=old.slice(oldGoalStart,old.indexOf(" := by\n",oldGoalStart));
  record("whole_original_source_goal_literal",oldGoal===c.retained_parent_goal);
  const oldAuditStart=oldAudit.indexOf("example\n")+8;
  record("literal_original_audit_arguments",oldAudit.slice(oldAuditStart,oldAuditStart+c.original_public_arguments.length)===c.original_public_arguments);
  const oldAuditGoalStart=oldAuditStart+c.original_public_arguments.length+" :\n".length;
  const oldAuditGoal=oldAudit.slice(oldAuditGoalStart,oldAudit.indexOf(" := by\n",oldAuditGoalStart));
  record("whole_original_expanded_audit_literal",oldAuditGoal===c.retained_expanded_parent_goal);
  const sourceInverse=built.added.replace("("+c.original_new_consequence+") ∧\n            ("+c.new_consequence+")",c.original_new_consequence);
  record("new_source_consequence_exact_inverse",sourceInverse===c.original_added_conclusion);
  const auditInverse=built.expandedAdded.replace("("+c.original_expanded_new_consequence+") ∧\n            ("+c.expanded_new_consequence+")",c.original_expanded_new_consequence);
  record("new_audit_consequence_exact_inverse",auditInverse===c.original_expanded_added_conclusion);
  record("whole_parent_is_first_conjunct",built.goal.startsWith("    (\n"+oldGoal+"\n    ) ∧ ("));
  record("parent_returned_directly",c.proof.includes("refine ⟨hparent,?_⟩"));
  record("same_x_r_n_returned",c.proof.includes("⟨hL30,x,r,hxr,hx13")&&c.proof.includes("n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal"));
  record("same_universally_supplied_selected",c.new_consequence.includes("∀ selected,")&&c.proof.includes("intro hQFour hQNine selected hSelectedExit"));
  record("no_stale_time_variable_in_new_selected_arm",!/\bt\b/.test(c.new_consequence));
  record("no_new_selected_witness_choice",!c.proof.includes("obtain ⟨selected"));
  record("separate_pair_count",c.new_consequence.includes("∃ pairs,")&&!c.new_consequence.includes("∃ n,"));
  record("original_actual_guards_retained",c.new_consequence.includes("u (((x+2)+n)+1)=5")&&c.new_consequence.includes("Q j=4 → Q m=9"));
  record("no_new_U9_guard",!c.new_consequence.includes("u (k+1)=9")&&!c.new_consequence.includes("u k=9 →"));
  record("T_low2_from_original_prefix",c.proof.includes("List.cons.inj hOriginalPrefix")&&c.proof.includes("List.cons.inj hFirstPrefix.2")&&c.proof.includes("initial_successor_low_two u L huAdm hL hcU hFirstPrefix.1 hSecondPrefix.1"));
  record("prefix_argument_unchanged",c.proof.includes("[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp"));
  record("actual_clock_aliases_explicit",["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"].every(x=>c.proof.includes(x)));
  record("actual_E_aliases_explicit",["change columnSum e E k=8 at hEValue","change carry (columnSum e E) (E-k)=0 at hEBack","change carry (columnSum e E) (k+1)=0 at hELowNext"].every(x=>c.proof.includes(x)));
  record("full_inlet_20_fields_projected",c.proof.includes("_hAPrevious,_hAPreviousBound⟩ := hPointCopy"));
  record("matched_E_frame_derived",c.proof.includes("hELowNext.trans hEBack.symm")&&c.proof.includes("⟨hEFrame,hELowFrame,hUL,hUB,hTL,hTB,hRL,hRB⟩"));
  record("original_selected_room_derived",c.proof.includes("hSelectedStrict selected hSelectedExit")&&c.proof.includes("(Nat.succ_le_of_lt hStrict)"));
  record("original_Q_prefix_start",c.proof.includes("(Nat.le_succ k)"));
  record("complete_selected_certificate_passed",c.proof.includes("have hSelectedGeneric : ElevenFiveFourMirroredPairedFirstExit.MirroredSelectedExit u L k selected :=\n    hSelectedExit"));
  record("generic_call_20_arguments",provenance.generic_call.length===20&&c.proof.includes("(columnSum e E) u E L k k selected heAdm huAdm hLE heg heu\n    hcU hcT hcR hTTwo hPairFrame (Nat.le_succ k) (Nat.succ_le_of_lt hStrict)\n    hSelectedGeneric"));
  record("single_generic_endpoint_call",(c.proof.match(/\.mirrored_paired_first_non_nine/g)||[]).length===1);
  record("no_large_actual_context_omega",!/\bomega\b/.test(c.proof));
  record("complete_new_audit_expansion",!/\bMirrored(?:SelectedExit|PairedStop|PairRecord|PairProfile|PairFrame|NinePoint|ThirdRow)\b/.test(c.expanded_new_consequence));
  record("full1_example_and_query",(audit.match(/^example$/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1);
  record("full1_source_query",(source.match(/^#print axioms /gm)||[]).length===1);
  record("both_native_audit_renderers",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n"===audit);
  record("two_literal_imports",canon((source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))===canon(c.imports));
  record("no_holes_custom_axioms",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(source));
  record("no_native_or_provider_actions",provenance.execution.native_runs===0&&provenance.execution.provider_original_reads===0&&provenance.execution.ref_mutations===0);
  const names=["reflected_carry","nongrowth_equation","initial_successor_low_two"];
  const helpers=names.map(n=>files["copied/"+n+".lean.txt"].trimEnd()).join("\n\n")+"\n\n";
  record("three_literal_private_copies",helpers===c.copied_helpers);
  for(const name of names) record("helper_pin:"+name,canon(pin(files["copied/"+name+".lean.txt"]))===canon(provenance.private_prefix_helpers.helpers[name].pin));
  record("parent_source_pin",pin(old).sha256==="8b268c31baef648c03e2d1a2a2790e041260f6e1d41033fd57d8f422a1a6166e");
  record("parent_audit_pin",pin(oldAudit).sha256==="27237a46c6f3d062cb01b587008100986c33ceeae67cd109576d2000b937dba4");
  record("generic_source_pin",pin(files["context/PairedFirstExit.lean.txt"]).sha256==="67ad9fc21a74b226a2967494ae3b3f820506de07871ef16956e92aee3f4f13a1");
  record("generic_audit_pin",pin(files["context/PairedFirstExit.ImportedAudit.lean.txt"]).sha256==="69e9f46808d28ea41e52071747a51257cd812f7151a5c57eaea821b2e464ea48");
  return {schema:"p196-actual-paired-first-exit-author-static-report-v1",status:"PASS_SOURCE_STATIC_ONLY",checks:results.length,results,source:pin(source),audit:pin(audit),native_executions:0,proof_acceptance:false};
}

export function verify(files) {
  const report=verifyBase(files),d=JSON.parse(files["AUDIT_SCOPE_DELTA.json"]),c=JSON.parse(files["CONSTRUCTION.json"]);
  const add=(name,pass)=>{if(!pass)throw Error("Audit-scope R1 check failed: "+name);report.results.push({name,pass:true});};
  const audit=files["ImportedAudit.lean.txt"],source=files["ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedFirstExit.lean.txt"];
  add("R1_source_byte_identical",canon(pin(source))===canon(d.source_unchanged));
  add("R1_header_exact_inverse",d.new_audit_header.replace(d.added_block,"")===d.old_audit_header);
  add("R1_complete_original_audit_reconstructed",canon(pin(audit.replace(d.added_block,"")))===canon(d.old_audit));
  add("R1_current_audit_exact_pin",canon(pin(audit))===canon(d.new_audit));
  add("R1_inherited_UniformNineRun_scope",c.audit_header.includes("open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun\n"));
  add("R1_entire_example_type_unchanged",audit.slice(d.new_audit_header.length)===audit.replace(d.added_block,"").slice(d.old_audit_header.length));
  add("R1_scope_336_bytes",pin(d.added_block).bytes===336);
  report.schema="p196-actual-paired-first-exit-audit-scope-r1-author-report-v1";
  report.checks=report.results.length;report.repair=d;
  return report;
}
