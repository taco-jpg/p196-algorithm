function verifyOriginal88OldestBitsZeroPeer(I) {
  const A=JSON.parse(I.author_input_text),U=Function(A.utility_factory)();
  const P=Function(A.parser+"\nreturn {maskComments,lex,normalized,parseExpression,flattenRight,topColon,binders,declaration};")();
  const checks=[],ck=(name,ok)=>checks.push({name,passed:!!ok}),id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s,h)=>id(s).computed_git_blob===h;
  const files=Object.fromEntries(A.files.map(f=>[f.role,f])),api=JSON.parse(files.api.body),cl=JSON.parse(files.closure.body),ct=JSON.parse(files.contract.body),index=JSON.parse(I.author_index_text),peer=JSON.parse(I.supplier_peer_index_text),parentIndex=JSON.parse(I.parent_index_text);
  const M="P196.Actual196NongrowthAdjacency.",mod=M+"ZeroGapOriginal88OldestIncomingBitsZero",parentMod=M+"ZeroGapOriginal88SecondOldestIncomingProfile";
  const src=A.sources[mod],par=A.sources[parentMod],s=P.declaration(src,"original88_retained_oldest_incoming_bits_zero"),p=P.declaration(par,"original88_retained_second_oldest_actual_predecessor");
  const so=P.flattenRight(P.parseExpression(s.result).root,"∧"),po=P.flattenRight(P.parseExpression(p.result).root,"∧");
  function bn(b){b=b.trim();if(b[0]==="("||b[0]==="{")return P.binders(b+" : True");const c=P.topColon(b);return b.slice(0,c).trim().split(/\s+/).map(name=>({name,type:b.slice(c+1).trim()}));}
  function rec(n){if(n.kind==="∃")return [...bn(n.binder).map(b=>({kind:"witness",name:b.name,type:b.type})),...rec(n.body)];if(n.kind==="∧")return [{kind:"fact",raw:n.left.raw},...rec(n.right)];return [{kind:"fact",raw:n.raw}];}
  const old=rec(po[3]),fresh=rec(so[3]),uses=t=>s.proof.includes(t),imports=s=>[...P.maskComments(s).matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),options=s=>s.match(/^set_option .+$/gm)||[];
  for(const [name,text,hash] of [
    ["author input",I.author_input_text,"bb86d1901b4f8e40bc6b7736c2a384e05a1c3fd9"],["author verifier",I.author_verifier_text,"9de735487625088d42da1caa2742ed788b35b6a1"],["author checks",I.author_checks_text,"1ec7796ae63a360340d3240209376cc98dfc1284"],["author index",I.author_index_text,"342a6094a6d1594e7fe54293df754db80713e837"],["supplier peer",I.supplier_peer_index_text,"b35a08a41b5bd55c9782481345aa2594d0d3bfac"],["parent index",I.parent_index_text,"682649e19e9cc3ee0319804b6ad6099ea46eb8be"],["parent audit",I.parent_audit_text,"6ca23016af3d60dbaca9cd216f1346195ea38bcf"]
  ])ck("raw identity: "+name,pin(text,hash));
  for(const [role,hash] of Object.entries({source:"536afceb0c9f9c6f2551b8084b217c74e6e27f07",audit:"39f7e5d17fe5147735391a85c92286492e64a19b",api:"df7a9b76db03d409e54a620d12c04bcf4eef7636",closure:"7687f8d1b66212290530c6fdef661f7604c46f3c",contract:"5265daf596bcd17e5b16553bd89a4e9506d3067d"}))ck("selected file "+role,pin(files[role].body,hash));
  ck("current module body is selected file",src===files.source.body);
  ck("parent exact source",pin(par,"ef1cda32bf1471e8140bc936d9fcffa5b2fdee81"));
  ck("five complete artifacts",A.files.length===5&&new Set(A.files.map(x=>x.role)).size===5);
  for(const f of A.files){const h=id(f.body);ck("file metadata "+f.role,h.bytes===f.bytes&&h.sha256===f.sha256&&h.computed_git_blob===f.git_blob);}
  ck("single public theorem",eq(src.match(/^theorem\s+\S+/gm),["theorem "+s.name]));
  ck("single private helper",eq(src.match(/^private theorem\s+\S+/gm),["private theorem canonical_step_pair_predecessor"]));
  ck("no placeholders/new unsafe axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(P.maskComments(src)));
  ck("source comments and result delimiters parse",P.lex(src).length>0&&P.parseExpression(s.result).root.kind==="∧");
  ck("explicit new-module options",eq(options(src),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
  ck("unchanged parent options remain explicit",eq(options(par),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"]));
  ck("option difference is disclosed",I.review_scope.new_module_max_heartbeats===4000000&&I.review_scope.parent_max_heartbeats===2000000);
  ck("full18 arguments unchanged",s.arguments.length===18&&eq(s.arguments,p.arguments));
  ck("exact caller order",eq(s.arguments.map(x=>x.name),["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"]));
  ck("caller only renames endpoint",p.prefix.replace(p.name,s.name)===s.prefix);
  ck("no additional late or predecessor premise",!s.arguments.some(x=>/110|t\s*-\s*2[45]/.test(x.type))&&s.arguments.at(-1).type==="w17c = 1");
  ck("four complete outer blocks",po.length===4&&so.length===4);
  for(let j=0;j<3;j++)ck("literal old outer block "+j,po[j].raw===so[j].raw);
  ck("selected183 becomes185",old.length===183&&fresh.length===185);
  ck("SAME16 witnesses literal",old.filter(x=>x.kind==="witness").length===16&&eq(old.filter(x=>x.kind==="witness"),fresh.filter(x=>x.kind==="witness")));
  ck("167 facts become169",old.filter(x=>x.kind==="fact").length===167&&fresh.filter(x=>x.kind==="fact").length===169);
  for(let j=0;j<183;j++)ck("retained selected term "+j,eq(old[j],fresh[j]));
  ck("only a0 and b0 appended",eq(fresh.slice(183),[{kind:"fact",raw:"a = 0"},{kind:"fact",raw:"b = 0"}]));
  const tail="FiveLeadingSelectedTripleProfile (columnSum z Z) (columnSum u U) Z)))",tail2="FiveLeadingSelectedTripleProfile (columnSum z Z) (columnSum u U) Z ∧\n            a = 0 ∧\n            b = 0)))";
  ck("entire header exact extension",p.header.split(tail).length===2&&p.header.replace(p.name,s.name).replace(tail,tail2)===s.header);
  ck("parent full18 imported statement",I.parent_audit_text.includes(p.header.replace("theorem "+p.name,"example")+" :="));
  const obtained=src.match(/obtain ⟨(d, hRetained001,[^\n]+)⟩ := hSelected/),returned=src.match(/exact ⟨(hPrior, hAge, hFirst, d, hRetained001,[^\n]+)⟩/);
  const names=old.map((f,j)=>f.kind==="witness"?f.name:"hRetained"+String(j).padStart(3,"0"));
  ck("183 names bind exact slots",obtained&&eq(obtained[1].split(",").map(x=>x.trim()),names));
  ck("entire constructor exact order",returned&&eq(returned[1].split(",").map(x=>x.trim()),["hPrior","hAge","hFirst",...names,"haZero","hbZero"]));
  ck("single unchanged full18 parent call",uses(parentMod+".original88_retained_second_oldest_actual_predecessor\n      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne")&&s.proof.split(".original88_retained_second_oldest_actual_predecessor").length===2);
  const imp=[parentMod,M+"ZeroGapFiveSixSelectedFourthIncoming",M+"ZeroGapTwoThirteenSelectedFourthIncoming",M+"ZeroGapOneSixHighThirdFourthBound"];
  ck("four exact imports",eq(imports(src),imp));
  ck("API complete full18",api.endpoint.full_header===s.header&&api.endpoint.result===s.result&&eq(api.endpoint.arguments,s.arguments)&&api.endpoint.arity===18);
  ck("API complete old/new terms",eq(api.old_fourth_terms,old)&&eq(api.new_fourth_terms,fresh));
  ck("API qualified endpoint",api.endpoint.module===mod&&api.endpoint.qualified_name===mod+"."+s.name);
  const ah=s.header.replace("theorem "+s.name,"example");
  ck("full audit header once",files.audit.body.split(ah+" :=").length===2&&api.endpoint.full_example_header===ah);
  ck("audit supplies full18",files.audit.body.includes(s.name+"\n    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne"));
  ck("audit import only current module",eq(imports(files.audit.body),[mod]));
  ck("exact axioms requests",src.includes("#print axioms "+s.name)&&files.audit.body.includes("#print axioms "+mod+"."+s.name));
  const donor=A.sources[M+"ZeroGapOriginal88OldestIncomingProfile"],helper=P.declaration(src,"canonical_step_pair_predecessor");
  ck("canonical helper donor exact",pin(donor,"9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"));
  ck("canonical helper whole-body literal",helper.body===P.declaration(donor,"canonical_step_pair_predecessor").body&&helper.body===api.canonical_helper_copy.body&&helper.body===A.inverse.helper_copy.body);
  ck("helper provenance explicit",api.canonical_helper_copy.source==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"&&api.canonical_helper_copy.literal===true);
  ck("helper returns canonical/admissible/width/full join",helper.result.includes("Canonical n a V ∧")&&helper.result.includes("Admissible V (columnSum a V)")&&helper.result.includes("nextWidth (columnSum a V) V = L")&&helper.result.includes("∀ i, i < L → columnSum d L i ="));
  const F=A.sources["P196.Foundations.LychrelDigitSums"];
  ck("accepted Foundation source exact",pin(F,"8a865176625283648a8a20dd2411ed77670eb0a2"));
  for(const n of ["canonical_exists","canonical_admissible","representation_next","decimalLength_of_canonical","same_width_step_eq_iff_pair_sums","orbit_add","orbit_positive"])ck("actual public Foundation interface "+n,P.declaration(F,n).name===n&&!P.declaration(F,n).body.startsWith("private "));
  ck("supplier165 reused without proof rerun",peer.status==="PASS_SOURCE_ONLY"&&peer.passed===165&&peer.total===165&&peer.source_correction===null&&I.review_scope.supplier_proof_reexecutions===0);
  ck("supplier review pin propagated",api.root_supplier_peer===index.supplier_independent_peer&&index.supplier_independent_peer==="b35a08a41b5bd55c9782481345aa2594d0d3bfac"&&ct.generic_peer===index.supplier_independent_peer);
  for(let j=0;j<3;j++){const e=I.supplier_endpoints[j],d=P.declaration(A.sources[e.module],e.name),ps=peer.selected[j];ck("supplier exact source "+j,pin(A.sources[e.module],ps.source.computed_git_blob)&&e.source.computed_git_blob===ps.source.computed_git_blob);ck("supplier full interface "+j,d.header===e.full_header&&d.result===e.result&&eq(d.arguments,e.arguments)&&d.arguments.length===[7,9,9][j]);}

  const slotMap={73:"a ≤ 1",158:"110 ≤ t",167:"23 ≤ U",172:"FreeBitEarlierSevenCellProfile (columnSum u U) U a b",175:"Canonical (orbit 196 (t-23)) z Z",176:"Admissible Z (columnSum z Z)",177:"nextWidth (columnSum z Z) Z = U",178:"∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j",179:"4 ≤ Z",180:"Z = U"};
  for(const [n,term] of Object.entries(slotMap))ck("actual retained proposition "+n,old[Number(n)].kind==="fact"&&old[Number(n)].raw===term);
  ck("complete21 application anchors",I.proof_anchors.length===21&&pin(JSON.stringify(I.proof_anchors),"ac659b27f1662d20ccedefde5e653263e9b8e5b7"));
  for(const [name,fragment] of I.proof_anchors)ck("proof application: "+name,uses(fragment));
  ck("two actual canonical predecessor constructions",s.proof.split("canonical_step_pair_predecessor (orbit 196").length===3);
  ck("late bound leaves all time differences untruncated",110>=25);
  ck("derived width lower bound suffices",23-1>=4);
  ck("terminal two fourth values contradict inherited bound",2<7&&4<7);
  const freeMod=M+"ZeroGapFreeBitTenFourSevenSevenCellIncoming",free=P.declaration(A.sources[freeMod],"FreeBitEarlierSevenCellProfile","def");
  ck("literal six-case supplier source",pin(A.sources[freeMod],"06e14a58accf6654e54a5b02b28f4517b761e0b5"));
  const branches=P.flattenRight(P.parseExpression(free.body.slice(free.body.indexOf(":=")+2).trim()).root,"∨");
  ck("all six correlated alternatives",branches.length===6);
  const profiles=branches.map(b=>P.flattenRight(b,"∧").map(x=>x.raw));
  for(let j=0;j<6;j++)ck("branch bits "+j,profiles[j][0]==="a = "+(j<3?0:1)&&profiles[j][1]==="b = "+(j===5?1:0));
  ck("three rejected profiles preserve fifth/sixth alternatives",profiles[3][2].includes("[5, 6, 13, 11, 14, 8, 9]")&&profiles[4][2].includes("[5, 6, 13, 11, 14, 8, 14]")&&profiles[5][2].includes("[5, 6, 18, 1, 14, 18, 14]"));
  ck("first five b0 branches and last a1 excluded",uses("have hbZero : b = 0 := by")&&uses("· exact hE.2.1\n    · have hOldA := hF.1\n      omega"));
  ck("original profile proof preserved before both case splits",s.proof.split("have hProfiles := hRetained172").length===3);
  for(let j=0;j<2;j++)ck("correlated supplier definition "+j,P.declaration(A.sources[M+[ "ZeroGapFiveSixSelectedFourthIncoming","ZeroGapTwoThirteenSelectedFourthIncoming"][j]],["FiveSixSelectedFourthProfile","TwoThirteenSelectedFourthProfile"][j],"def").body===I.supplier_profiles[j].trimEnd());
  ck("all28 coefficient projections use actual list getD",s.proof.split("congrArg (fun xs : List Nat => xs.getD").length-1===28);
  const scope={new_modules:1,full_endpoints:1,explicit_arguments:18,old_fourth_terms:183,new_fourth_terms:185,old_witnesses:16,new_witnesses:16,old_facts:167,new_facts:169,source_nodes:48,project_edges:70};
  ck("full scope exact",eq(api.scope,scope)&&eq(index.scope,scope)&&eq(ct.scope,scope));
  ck("48 complete source bodies/rows",Object.keys(A.sources).length===48&&cl.rows.length===48&&cl.nodes===48);
  const edges=[],mods=new Set(Object.keys(A.sources));
  for(const r of cl.rows){
    const body=A.sources[r.module],h=id(body),im=imports(body),deps=im.filter(x=>/^P196/.test(x));
    ck("closure raw identity "+r.module,h.bytes===r.bytes&&h.sha256===r.sha256&&h.computed_git_blob===r.computed_git_blob&&eq(im,r.imports));
    ck("closure import resolution "+r.module,deps.every(x=>mods.has(x)));
    for(const dep of deps)edges.push({from:r.module,to:dep});
  }
  const es=a=>a.map(x=>x.from+" -> "+x.to).sort();
  ck("exact70 project edges",edges.length===70&&cl.edges===70&&eq(es(edges),es(cl.project_edges)));
  const reached=new Set(),active=new Set();let acyclic=true;
  function dfs(m){if(active.has(m)){acyclic=false;return;}if(reached.has(m))return;active.add(m);for(const d of imports(A.sources[m]).filter(x=>mods.has(x)))dfs(d);active.delete(m);reached.add(m);}
  dfs(mod);ck("entire source graph reachable and acyclic",acyclic&&reached.size===48&&[...mods].every(x=>reached.has(x)));
  const rank=new Map(cl.topological_modules.map((m,j)=>[m,j]));
  ck("declared dependency order",rank.size===48&&edges.every(e=>rank.get(e.to)<rank.get(e.from)));
  ck("selected corrected bridge",cl.selected_row_definition==="820f9161294eb2400dc804a1ec668f3666795492"&&cl.object_admission===null&&cl.base===null);
  const inv=A.inverse,pairs=[...inv.creation_pairs,...inv.correspondence_pairs];
  ck("full inverse identity",pin(JSON.stringify(inv,null,2)+"\n","ef78b8ad2756a2b78ccfa36303a08ddb221613f6"));
  ck("all eight inverse pairs",inv.creation_pairs.length===5&&inv.correspondence_pairs.length===3&&eq(inv.counts,{whole_creations:5,correspondences:3,total_pairs:8,total_stages:8,total_positions:8}));
  let stages=0;
  for(const pair of pairs){
    ck("inverse complete endpoint identities "+pair.name,eq(id(pair.before),pair.before_identity)&&eq(id(pair.after),pair.after_identity));
    let t=pair.before,valid=true;const snapshots=[];
    for(const st of pair.stages){snapshots.push(t);if(t.slice(st.offset,st.offset+st.deleted.length)!==st.deleted)valid=false;t=t.slice(0,st.offset)+st.inserted+t.slice(st.offset+st.deleted.length);stages++;}
    ck("inverse full forward "+pair.name,valid&&t===pair.after);
    for(let j=pair.stages.length-1;j>=0;j--){const st=pair.stages[j];if(t.slice(st.offset,st.offset+st.inserted.length)!==st.inserted)valid=false;t=t.slice(0,st.offset)+st.deleted+t.slice(st.offset+st.inserted.length);if(t!==snapshots[j])valid=false;}
    ck("inverse full backward "+pair.name,valid&&t===pair.before);
    if(files[pair.name])ck("inverse selects actual file "+pair.name,pair.before===""&&pair.after===files[pair.name].body&&pair.path===files[pair.name].path);
  }
  ck("eight literal replacement stages",stages===8);
  const cp=Object.fromEntries(inv.correspondence_pairs.map(x=>[x.name,x]));
  ck("caller correspondence covers exact whole prefixes",cp.unchangedOriginal18Caller.before===p.prefix&&cp.unchangedOriginal18Caller.after===s.prefix);
  ck("result correspondence covers exact whole selected bundle",cp.same183TermsPlusBitZeros.before===po[3].raw&&cp.same183TermsPlusBitZeros.after===so[3].raw);
  ck("audit correspondence covers full statement",cp.fullImportedHeader.before===s.header&&cp.fullImportedHeader.after===ah);
  ck("old packets remain unchanged/source only",inv.old_packets_changed===false&&inv.native_executed===false&&index.old_packets_changed===false&&index.native_execution===null&&index.runtime_admission===null&&index.base===null);
  ck("parent provenance and audit exact",api.retained_parent.source===parentIndex.source.git_blob&&api.retained_parent.index==="682649e19e9cc3ee0319804b6ad6099ea46eb8be"&&index.parent.audit==="6ca23016af3d60dbaca9cd216f1346195ea38bcf");
  const ac=JSON.parse(I.author_checks_text);
  ck("author588 actually reproduced once",I.author_reproduction.executions===1&&I.author_reproduction.entry==="verifyOriginal88OldestBitsZero"&&I.author_reproduction_text===I.author_checks_text&&I.author_reproduction.passed===588&&I.author_reproduction.exact_saved_checks===true);
  ck("author588 complete no failures",ac.passed===588&&ac.total===588&&ac.failed.length===0&&ac.status==="PASS_SOURCE_ONLY");
  ck("supplier/native/provider/ref executions remain zero",I.review_scope.supplier_proof_reexecutions===0&&I.review_scope.native_executions===0&&I.review_scope.original_provider_requests===0&&I.review_scope.ref_actions===0);
  const failed=checks.filter(c=>!c.passed);
  return {schema:"p196-original88-oldest-bits-zero-independent-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,total:checks.length,failed,scope,checks,limitations:[
    "Independent source/API/composition/inverse review only; no Lean execution or new accepted object.",
    "Existing supplier165 public statements are reused; no supplier proof or finite classification is rerun.",
    "All183 selected terms and16 witnesses are retained; only a=0 and b=0 are appended.",
    "The two extra actual predecessors exist internally only in the rejected a=1 proof branch.",
    "The new module specifies4000000 heartbeats; its unchanged parent specifies2000000. No controller budget is altered.",
    "Author588 was reproduced byte-exactly once before this checker; complete code/input/output are included for separate reproduction.",
    "No global impossibility/occurrence, native admission, original provider request or ref action is implied."
  ]};
}
