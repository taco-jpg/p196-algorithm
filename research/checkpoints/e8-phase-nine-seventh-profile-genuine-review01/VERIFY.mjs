// Independent static source/API/dependency/whole-tree verifier. No network or Lean execution.
export function verifySeventhPeer(input,bodies,helpers) {
  const checks=[];
  const check=(name,ok,detail={})=>checks.push({check:name,result:ok?"PASS":"FAIL",...detail});
  const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
  const equal=(x,y)=>JSON.stringify(canonical(x))===JSON.stringify(canonical(y));
  const pin=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
  const body=p=>{if(typeof bodies[p.git_blob]!=="string")throw Error("Missing ordinary body "+p.git_blob);return bodies[p.git_blob];};
  const same=(s,p)=>equal(helpers.textPin(s),pin(p));
  const allFiles=[...input.input_files,...input.additional_inputs];
  const byRole=role=>{const f=allFiles.find(f=>f.role===role);if(!f)throw Error("Missing role "+role);return f;};
  const json=role=>JSON.parse(body(byRole(role).pin));
  for(const f of allFiles) {
    const p=helpers.textPin(body(f.pin));
    check("ordinary-git:"+f.role,p.git_blob===f.pin.git_blob,{git_blob:f.pin.git_blob});
    check("ordinary-sha256:"+f.role,p.sha256===f.pin.sha256);
    check("ordinary-length:"+f.role,p.bytes===f.pin.bytes);
  }
  const handoff=json("HANDOFF"),inventory=json("INVENTORY"),custody=json("CUSTODY");
  const packet=json("SOURCE_PACKET"),api=json("COMPLETE_SOURCE_API"),dep=json("COMPLETE_LOGICAL_DEPENDENCIES");
  const derivation=json("MATHEMATICAL_DERIVATION"),src=body(api.source),status=json("SOURCE_ONLY_STATUS");
  check("all32-primary-payloads",input.input_files.length===32&&inventory.payload_count===32&&custody.full_payload_count===32);
  check("primary-byte-sum",input.input_files.reduce((n,f)=>n+f.pin.bytes,0)===3475192&&inventory.total_bytes===3475192&&custody.total_full_payload_bytes===3475192);
  check("primary-unique-paths",new Set(input.input_files.map(f=>f.path)).size===32);
  check("author-inventory-exact",equal(input.input_files.map(f=>[f.path,f.role,pin(f.pin)]),inventory.entries.map(f=>[f.path,f.role,pin(f)])));
  check("subject-source",api.source.git_blob==="11779edc1b41ccefd05ede776a9884e73fd44860"&&same(src,api.source));
  check("subject-candidate",equal(input.subject,handoff.candidate)&&equal(input.subject,inventory.candidate)&&equal(input.subject,custody.candidate));
  check("packet-identity",equal(pin(handoff.packet),pin(byRole("SOURCE_PACKET").pin))&&equal(pin(custody.packet),pin(handoff.packet)));
  check("api-identity",equal(pin(handoff.source_api),pin(byRole("COMPLETE_SOURCE_API").pin))&&equal(pin(custody.api),pin(handoff.source_api)));
  check("dependencies-identity",equal(pin(handoff.dependencies),pin(byRole("COMPLETE_LOGICAL_DEPENDENCIES").pin))&&equal(pin(custody.dependencies),pin(handoff.dependencies)));
  check("single-exact-import",equal(src.split("\n").filter(l=>l.startsWith("import ")),["import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"])&&equal(api.imports,["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]));
  check("resource-and-elaboration-options",equal(src.split("\n").filter(l=>l.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
  check("no-bypass-tokens",!/\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b|ofReduceBool/.test(src));
  function maskComments(s) {
    const out=s.split("");let block=0,line=false,quote=false,escape=false;
    for(let i=0;i<s.length;i++) {
      if(line){if(s[i]==="\n")line=false;else out[i]=" ";continue;}
      if(block){if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";block++;i++;}
        else if(s.slice(i,i+2)==="-/"){out[i]=out[i+1]=" ";block--;i++;}
        else if(s[i]!=="\n")out[i]=" ";continue;}
      if(quote){if(escape)escape=false;else if(s[i]==="\\")escape=true;else if(s[i]==='"')quote=false;continue;}
      if(s[i]==='"'){quote=true;continue;}
      if(s.slice(i,i+2)==="--"){out[i]=out[i+1]=" ";line=true;i++;continue;}
      if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";block=1;i++;}
    }
    if(block||quote)throw Error("Unterminated Lean comment or string");
    return out.join("");
  }
  const cachedCommands=new Map();
  function commands(s) {
    if(cachedCommands.has(s))return cachedCommands.get(s);
    const clean=maskComments(s);
    const rs=[...clean.matchAll(/^(?:(?:private|protected|noncomputable) +)*(def|theorem|abbrev|structure|inductive|macro|namespace|end|open|set_option|#print|import)\b/gm)];
    const result=rs.map((m,i)=>({start:m.index,limit:rs[i+1]?.index??s.length,kind:m[1]}));
    const out={clean,result};cachedCommands.set(s,out);return out;
  }
  function span(label,s,d) {
    const c=commands(s),cmd=c.result.find(r=>r.start===d.start_utf16);
    check("span-start:"+label,!!cmd&&cmd.kind===d.kind);
    check("span-bounds:"+label,0<=d.start_utf16&&d.start_utf16<d.type_end_utf16&&d.type_end_utf16<=d.body_start_utf16&&d.body_start_utf16<=d.end_utf16&&d.end_utf16<=s.length);
    check("span-header:"+label,s.slice(d.start_utf16,d.type_end_utf16)===d.header&&same(d.header,d.header_pin));
    check("span-whole:"+label,s.slice(d.start_utf16,d.end_utf16)===d.text&&same(d.text,d.pin));
    const separator=d.kind==="macro"?"=>":d.kind==="structure"||d.kind==="inductive"?"where":":=";
    check("span-separator:"+label,c.clean.slice(d.type_end_utf16,d.body_start_utf16).trim()===separator);
    check("span-complete-tail:"+label,!!cmd&&d.end_utf16<=cmd.limit&&c.clean.slice(d.end_utf16,cmd.limit).trim()==="");
    const name=d.kind==="macro"?/^macro +"([^"]+)"/.exec(d.header)?.[1]:/^(?:(?:private|protected|noncomputable) +)*\w+ +([A-Za-z_][A-Za-z_0-9'.]*)/.exec(d.header)?.[1];
    check("span-name-private:"+label,name===d.name&&d.private===d.header.startsWith("private "));
  }
  const own=api.own_declarations;
  const ownCommands=commands(src).result.filter(x=>["def","theorem","abbrev","structure","inductive","macro"].includes(x.kind));
  check("complete17-declarations",own.length===17&&equal(ownCommands.map(x=>[x.start,x.kind]),own.map(x=>[x.start_utf16,x.kind])));
  for(const d of own)span("own:"+d.name,src,d);
  for(const d of api.supplier_spans)span("supplier:"+d.provider_key+":"+d.name,body(d.source),d);
  check("complete55-supplier-spans",api.supplier_spans.length===55&&packet.complete_supplier_spans===55);
  const expectedNames=["NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_selected_seventh_profile","NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_ten_thirteen_seventh_ge_ten"];
  check("two-exact-public-names",equal(api.public_endpoints.map(x=>x.name),expectedNames));
  for(const e of api.public_endpoints) {
    const d=own.find(d=>api.namespace+"."+d.name===e.name);
    check("public-entire-declaration:"+e.name,d?.kind==="theorem"&&!d.private&&equal(pin(d.pin),pin(e.pin))&&d.header===e.header);
    for(const [role,es] of [["handoff",handoff.public_endpoints],["packet",packet.public_endpoints],["derivation",derivation.exact_public_types]]) {
      const v=es.find(x=>x.name===e.name);
      check("public-repeated-type:"+role+":"+e.name,!!v&&v.header===e.header&&equal(pin(v.header_pin),pin(e.header_pin)));
    }
    for(const literal of ["(k : Nat) (R : Nat → List Nat) (hk : 0<k)","(h : EightBulkMass.ReturningRightCaps (304*k) R)","(hw : 7≤(R 0).length)","(ha : capCell k R 9 4=6)","(hb : capCell k R 9 3=10)","(hc : capCell k R 9 2=10)","(hd : capCell k R 9 1=6)"])
      check("actual-public-premise:"+e.name+":"+literal,e.header.includes(literal));
  }
  check("only-two-public-theorems",own.filter(d=>d.kind==="theorem"&&!d.private).length===2);
  check("exact-two-print-selectors",equal(src.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>api.namespace+"."+x.slice(14)),expectedNames));
  const aliases=api.complete_private_macro_bindings;
  const usedAliases=[...new Set(src.match(/\bexisting[A-Za-z_0-9]+\b/g)||[])].sort();
  check("all15-used-aliases-bound",aliases.length===15&&equal(usedAliases,aliases.map(a=>a.macro).sort()));
  check("exact-three-new-aliases",equal(aliases.filter(a=>a.macro_provider==="new_source").map(a=>a.macro),["existingSeventhHighBound","existingSeventhZeroFiber","existingSeventhNineImage"]));
  for(const a of aliases) {
    const ms=body(a.macro_source);
    const p=ms.indexOf('macro "'+a.macro+'"');
    const cmd=commands(ms).result.find(x=>x.start===p);
    const t=cmd?ms.slice(p,cmd.limit).slice(0,commands(ms).clean.slice(p,cmd.limit).trimEnd().length):"";
    check("private-alias-body:"+a.macro,!!cmd&&same(t,a.macro_declaration_pin));
    check("private-alias-module:"+a.macro,t.includes("Lean.mkPrivateNameCore")&&t.includes("`"+a.module+"\n")&&t.includes("`"+a.qualified_declaration));
    check("private-target-not-reconstructed:"+a.macro,a.declaration.private===true&&a.qualified_declaration.endsWith("."+a.declaration.name)&&body(a.source).slice(a.declaration.start_utf16,a.declaration.end_utf16)===a.declaration.text);
    span("alias-target:"+a.macro,body(a.source),a.declaration);
  }
  const base=json("ONE_ADMITTED_BASE_MAP"),required=json("ORIGINAL_REQUIRED104"),sixth=json("ACCEPTED_SIXTH_ROOT"),target=json("ACCEPTED_SIXTH_TARGET"),iface=json("ACCEPTED_SIXTH_INTERFACE");
  check("one-624-map",Object.keys(base).length===624&&equal(pin(dep.accepted_input.map),pin(byRole("ONE_ADMITTED_BASE_MAP").pin)));
  check("complete104-original-records",required.count===104&&Object.keys(required.records).length===104&&equal(required.records,dep.complete_required104_records));
  for(const [name,r] of Object.entries(dep.complete_required104_records)) {
    check("accepted-whole-record:"+name,equal(r,base[name]));
    check("accepted-source-object-hashes:"+name,/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256)&&typeof r.source==="string"&&typeof r.object==="string");
    check("accepted-imports-provenance:"+name,Array.isArray(r.imports)&&typeof r.provenance==="object"&&r.provenance!==null);
    check("accepted-toolchain-no-shadow:"+name,name!=="Std"&&name!=="Lean.PrivateName"&&name.startsWith("P196."));
  }
  const seen=new Set(),busy=new Set(),external=new Set(),order=[];
  function walk(name) {
    if(seen.has(name))return;
    if(!name.startsWith("P196.")){external.add(name);return;}
    if(busy.has(name))throw Error("Cyclic accepted import "+name);
    const r=dep.complete_required104_records[name];if(!r)throw Error("Missing accepted import "+name);
    busy.add(name);for(const x of r.imports)walk(x);busy.delete(name);seen.add(name);order.push(name);
  }
  walk("P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement");
  check("exact104-transitive-closure",seen.size===104&&equal(order,dep.ordered_required_modules));
  check("exact-external-imports",equal([...external].sort(),["Lean.PrivateName","Std"])&&equal(dep.compiler_imports,["Lean.PrivateName","Std"]));
  check("sixth-is-separate-accepted-supplement",!base["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]&&dep.accepted_supplement.module==="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile");
  check("accepted-root-status",sixth.status==="ACCEPTED_LEAN_KERNEL_VERIFIED_EXACT_ONE_MODULE_ONE_ENDPOINT"&&sixth.accepted_module_count===1&&sixth.accepted_endpoint_count===1);
  check("accepted-root-source",same(body(sixth.source),sixth.source)&&equal(pin(sixth.source),pin(dep.accepted_supplement.source))&&iface.source.git_blob===sixth.source.git_blob);
  check("accepted-root-object-metadata",equal(pin(sixth.object),pin(dep.accepted_supplement.object))&&target.object_sha256===sixth.object.sha256&&target.source_sha256===sixth.source.sha256);
  check("accepted-target-status",target.status==="passed"&&target.module===dep.accepted_supplement.module&&equal(target.endpoints,dep.accepted_supplement.endpoints));
  for(const k of ["build","replay","endpoint_audit"])check("accepted-target-gate:"+k,target[k].exit_code===0&&target[k].wall_timeout===false&&target[k].status==="passed");
  check("accepted-unchanged-object-source",target.object_unchanged===true&&target.source_unchanged===true&&target.strict_object_and_replayed_object_identical===true);
  check("accepted-standard-axioms",equal(target.axioms,sixth.standard_axioms)&&Object.values(target.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  check("accepted-same104-input",equal(pin(sixth.accepted_inputs.complete_required_records),pin(byRole("ORIGINAL_REQUIRED104").pin))&&equal(pin(sixth.accepted_inputs.map),pin(dep.accepted_input.map))&&sixth.accepted_inputs.other_input_map_union===false);
  const si=api.supplier_spans.find(s=>s.name==="returning_phase_nine_upper_sixth_profile");
  check("accepted-exact-public-interface",sixth.exact_header===si.header+" :="&&same(si.text,si.pin));
  const up=api.supplier_spans.find(s=>s.name==="UpperSixthProfile");
  check("accepted-exact-profile",sixth.profile_definition.trim()===up.text.trim());
  for(const p of api.complete_provider_sources) {
    const s=body(p.pin),record=p.module===dep.accepted_supplement.module?dep.accepted_supplement:dep.complete_required104_records[p.module];
    check("complete-provider-source:"+p.module,same(s,p.pin)&&(record.source_sha256??record.source.sha256)===p.pin.sha256);
    check("complete-provider-imports:"+p.module,equal(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),record.imports));
  }
  check("logical106-not-runtime-union",equal(dep.logical_counts,{accepted_original_records:102,accepted_tail:1,accepted_carry:1,accepted_sixth_supplement:1,new_target:1,total:106})&&dep.runtime_admission_obligation.status==="NOT_CONSTRUCTED_OR_ASSUMED_BY_THIS_SOURCE_UNIT"&&dep.runtime_admission_obligation.owner==="root");
  check("runtime-map-null",sixth.new_derived_input_map===null&&dep.accepted_supplement.new_derived_input_map===null&&api.limitations.canonical_runtime_map===null&&handoff.runtime_boundary.new_map===null);
  check("no-pending-fifth-import",api.limitations.pending_fifth278_used===false&&!src.includes("import P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound"));
  const ownBy=Object.fromEntries(own.map(d=>[d.name,d]));
  function requires(name,fragments) {
    for(let i=0;i<fragments.length;i++)check("proof-interface:"+name+":"+i,ownBy[name].text.includes(fragments[i]),{fragment:fragments[i]});
  }
  requires("actual_seventh_trace",[
    "let j := 1+(R 0).length","existingPhaseElevenEdge k R hk h u",
    "have hlen (u : Nat) : (Q u).length=j+7",
    "existingCarry06AnchorLength 1 (R 0).length 7 (by decide)",
    "existingCarry06TailLt j 6 i hi","existingCarry06TailLt j 6 i hi6",
    "have hcrop : (rightFrameAt 9).targetLeft.length=0 := rfl",
    "have hcrop : (rightFrameAt 10).targetLeft.length=0 := rfl",
    "have hj : 1+(R 0).length+i-1=1+(R 0).length+(i-1) := by omega"]);
  requires("seventh_cap",["(hw : 7≤(R 0).length)","(u i : Nat) (hi : i≤6)","seventhCell k R u i=capCell k R u (7-i)","existingCarry06CapIndex 1 (R 0).length 7 i","existingPhaseElevenAppendGet"]);
  requires("selected_zero_seventh",[
    "(hy : A 9 2=9) (hc : L 9 2=1)","(he : L 9 1=1) (hf : L 10 1=0) (ht : L 11 2=1)",
    "have hcarry : (A 9 0+L 9 0)/10=1 := low90.symm.trans he",
    "have hzero : (A 10 0+L 10 0)/10=0 := low100.symm.trans hf",
    "have bounds := existingSeventhZeroFiber","(tr.coeff_bound 9 0) (tr.low_bound 9 0) (tr.high_bound 9 1)",
    "have h930 : H 9 3=0 := by omega","have h941 : H 9 4=1 := by omega",
    "have h920 : H 9 2=0 := by omega",
    "have q14high : A 9 1=14 → H 9 1=1",
    "have p14low : A 9 1=14 → A 9 0=14 → L 9 0=0",
    "have hp10 : A 10 0=9","have hq10 : A 10 1=9","have hy10 : A 10 2=9",
    "have next10 : A 10 3=13+L 9 3","have h103 : H 10 3=1",
    "have h102 : H 10 2=1","have h101 : H 10 1=1",
    "have hY : A 11 1=9+(A 10 0+1)%10",
    "have hlate : (A 11 1+L 11 1)/10=1 := low111.symm.trans ht",
    "exact existingSeventhNineImage (A 10 0) (L 10 0) (A 11 1) (L 11 1)"]);
  requires("ten_thirteen_seventh_lower",[
    "(hy : A 9 2=10) (hq : A 9 1=13)","(he : L 9 1=1) (ht : L 11 2=1)",
    "have lower : 9≤A 9 0 := by omega","have hp : A 9 0=9 := by omega",
    "have ep1 : L 9 0=1 := by omega","have h921 : H 9 2=1",
    "have h911 : H 9 1=1","have hp10 : A 10 0=0",
    "have hq10 : A 10 1=8","have l101 : L 10 1=0",
    "have h101 : H 10 1=0","have hq11 : A 11 1=8",
    "have low111 : L 11 2=(A 11 1+L 11 1)/10",
    "have l111b : L 11 1≤1 := tr.low_bound 11 1"]);
  requires("returning_phase_nine_selected_seventh_profile",[
    "have accepted := returning_phase_nine_upper_sixth_profile k R hk h",
    "have selected := accepted.2.2.1 hy hyLow",
    "selected.2.2.2 hq","seventh_cap k R hw 9 0",
    "(cy.trans hy) (ly.trans hyLow) (ca.trans ha) (cb.trans hb)",
    "(le.trans he) (lf.trans supplied.1) (lt.trans supplied.2)",
    "L 11 1=sixthLastLowAtEleven k R","simpa only [cq,cp,l90,l100,l111] using result"]);
  requires("returning_phase_nine_ten_thirteen_seventh_ge_ten",[
    "have accepted := returning_phase_nine_upper_sixth_profile k R hk h",
    "have selected := accepted.1 hy","rcases selected.1 with h13 | h14 | h18",
    "have ht : fifthLastLowAtEleven k R=1 := selected.2 (Or.inl hq)",
    "(cy.trans hy) (cq.trans hq) (le.trans he) (lt.trans ht)","simpa only [cp] using result"]);
  const expectedScans={seventhLastLowAtNine:[9,1],seventhLastLowAtTen:[10,1],sixthLastLowAtEleven:[11,2]};
  for(const [name,[u,b]] of Object.entries(expectedScans))check("actual-scan-definition:"+name,ownBy[name].text.includes("lowAt (fullRow k R "+u+") (rightFrameAt "+u+").lowIn ("+b+"+(R 0).length)"));
  for(let i=0;i<=6;i++) {
    check("symbolic-cap-offset:"+i,1+i===8-(7-i)&&7-i>=1);
    check("symbolic-current-cell-bound:"+i,1+i<8);
    check("symbolic-successor-at-most-end:"+i,1+i+1<=8);
  }
  check("minimum-width-seven-first-cap",1+7===8&&7-7===0);
  check("terminal-scan-is-not-extra-cell",1+6+1===8&&ownBy.SeventhTrace.text.includes("i≤6 → H u i=(A u i+H u (i+1))/10"));
  check("selected-profile-exact",ownBy.UpperSeventhProfile.text.includes("9≤p ∧ p≤14 ∧ (p=9 → e=1)")&&ownBy.UpperSeventhProfile.text.includes("(q=14 → p=14 → e=0)")&&ownBy.UpperSeventhProfile.text.includes("(((q=9 ∧ p=9) ∨ (q=14 ∧ p=14)) → f=0 ∧ t=1)"));
  // Only fixed local substitutions in the two new arguments; no graph census.
  for(const [q,p,e] of [[9,9,1],[14,14,0]])for(const h95 of [0,1])for(const l93 of [0,1])for(const h104 of [0,1]) {
    const h94=Math.floor((10+h95)/10),h93=Math.floor((6+h94)/10),h92=Math.floor((9+h93)/10),h91=Math.floor((q+h92)/10);
    const p10=(p+e)%10+(p+h91)%10,q10=(q+1)%10+(q+h92)%10,y10=(9+1)%10+(9+h93)%10,a10=(6+l93)%10+(6+h94)%10;
    const h103=Math.floor((a10+h104)/10),h102=Math.floor((y10+h103)/10),h101=Math.floor((q10+h102)/10),q11=q10%10+(p10+h101)%10;
    check("new-diagonal-substitution:"+[q,p,e,h95,l93,h104].join(","),h94===1&&h93===0&&h92===0&&p10===9&&q10===9&&y10===9&&h103===1&&h102===1&&h101===1&&q11===9);
  }
  for(const h93 of [0,1])for(const l100 of [0,1])for(const h102 of [0,1])for(const l111 of [0,1]) {
    const h92=Math.floor((10+h93)/10),h91=Math.floor((13+h92)/10),p10=(9+1)%10+(9+h91)%10,q10=(13+1)%10+(13+h92)%10;
    const l101=Math.floor((p10+l100)/10),h101=Math.floor((q10+h102)/10),q11=(q10+l101)%10+(p10+h101)%10,nextLow=Math.floor((q11+l111)/10);
    check("new-p-nine-contradiction:"+[h93,l100,h102,l111].join(","),h92===1&&h91===1&&p10===0&&q10===8&&l101===0&&h101===0&&q11===8&&nextLow===0);
  }
  const trees=input.fresh_trees;
  const norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})});
  for(const [sha,t] of Object.entries(trees))check("fresh-canonical-tree:"+sha,t.sha===sha&&t.truncated===false&&helpers.treeHash(t.tree)===sha);
  const commits=input.commits;
  check("fixed-parent-commit",commits.parent.sha==="140372f457960cd2412348b3154efc1cf9595280"&&commits.parent.tree.sha==="14d6952581cbe2271ffe815d95953ef661e574ff");
  check("candidate-parent-and-tree",commits.candidate.sha===input.subject.commit&&commits.candidate.tree.sha===input.subject.tree&&commits.candidate.parents.length===1&&commits.candidate.parents[0].sha===commits.parent.sha);
  check("author-evidence-sole-parent",commits.author_closure.sha===handoff.detached_evidence_closure.commit&&commits.author_closure.tree.sha===handoff.detached_evidence_closure.tree&&commits.author_closure.parents.length===1&&commits.author_closure.parents[0].sha===commits.candidate.sha);
  function auditOverlay(label,before,after,files) {
    const visited=[];
    function visit(prefix,bs,as) {
      const beforeEntries=bs?trees[bs].tree:[],afterEntries=trees[as].tree;
      const want=new Map(beforeEntries.map(e=>[e.path,norm(e)]));
      const touched=new Set();
      const local=files.filter(f=>f.path.startsWith(prefix));
      for(const f of local) {
        const rest=f.path.slice(prefix.length),slash=rest.indexOf("/"),name=slash<0?rest:rest.slice(0,slash);
        if(touched.has(name))continue;touched.add(name);
        if(slash<0) {
          check(label+":new-leaf:"+f.path,!want.has(name));
          const p=f.pin??{git_blob:f.sha,bytes:f.bytes};
          want.set(name,{path:name,mode:"100644",type:"blob",sha:p.git_blob,size:p.bytes});
        } else {
          const old=want.get(name),fresh=afterEntries.find(e=>e.path===name);
          check(label+":directory:"+prefix+name,(!old||old.type==="tree")&&fresh?.type==="tree");
          if(!fresh)throw Error("Missing directory "+prefix+name);
          visit(prefix+name+"/",old?.sha??null,fresh.sha);
          want.set(name,{path:name,mode:"040000",type:"tree",sha:fresh.sha});
        }
      }
      const expected=[...want.values()];
      check(label+":complete-overlay:"+prefix,equal(expected.slice().sort((a,b)=>a.path.localeCompare(b.path)),afterEntries.map(norm).sort((a,b)=>a.path.localeCompare(b.path)))&&helpers.treeHash(expected)===as);
      for(const e of beforeEntries)if(!touched.has(e.path))check(label+":unchanged-entry:"+prefix+e.path,equal(norm(e),norm(afterEntries.find(x=>x.path===e.path))));
      visited.push({path:prefix.replace(/\/$/,""),before:bs,after:as});
    }
    visit("",before,after);return visited;
  }
  check("packet-nonself-inventory",packet.files.length===26&&packet.file_count===26&&!packet.files.some(f=>f.path===packet.checkpoint+"/PACKET.json"));
  const candidateFiles=[...packet.files,{path:packet.checkpoint+"/PACKET.json",...pin(byRole("SOURCE_PACKET").pin)}];
  check("exact27-candidate-files",candidateFiles.length===27&&candidateFiles.every(f=>f.path.startsWith(packet.checkpoint+"/")));
  const candidateNodes=auditOverlay("candidate",commits.parent.tree.sha,commits.candidate.tree.sha,candidateFiles.map(f=>({path:f.path,pin:pin(f)})));
  check("candidate-eight-nodes",candidateNodes.length===8&&candidateNodes.filter(n=>n.before===null).length===5);
  const closure=json("CLOSURE_CHECKS");
  const closureNodes=auditOverlay("author-closure",commits.candidate.tree.sha,commits.author_closure.tree.sha,closure.ordinary_additions);
  check("seven-evidence-files-five-nodes",closure.ordinary_additions.length===7&&closureNodes.length===5);
  const finalFiles=[...candidateFiles.map(f=>({path:f.path,pin:pin(f)})),...closure.ordinary_additions.map(f=>({path:f.path,pin:{git_blob:f.sha,bytes:f.bytes}}))];
  for(const f of finalFiles) {
    let t=trees[commits.author_closure.tree.sha],e;
    const parts=f.path.split("/");
    for(let i=0;i<parts.length;i++){e=t.tree.find(e=>e.path===parts[i]);if(i<parts.length-1)t=trees[e.sha];}
    check("final-author-leaf:"+f.path,e.type==="blob"&&e.mode==="100644"&&e.sha===f.pin.git_blob&&e.size===f.pin.bytes);
  }
  check("no-compile-or-occurrence-claim",status.status==="UNCOMPILED_SOURCE_ONLY"&&handoff.compiler_status==="UNCOMPILED"&&api.limitations.suffix_occurrence===false&&api.limitations.realization===false&&api.limitations.unconditional_return_exclusion===false&&api.limitations.P196_verdict==="UNDECIDED");
  check("zero-review-actions",Object.values(input.actions).every(x=>x===0));
  const failed=checks.filter(x=>x.result==="FAIL");
  return {schema:"p196.e8.seventh-profile.genuine-independent-checks.v1",status:failed.length?"FAIL":"PASS_SOURCE_API_DEPENDENCIES_AND_CUSTODY_ONLY",subject:input.subject,source:pin(api.source),check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,source_compiled:false,native_acceptance:null,graph_census:0,accepted_proof_replay:0,actions:input.actions};
}
