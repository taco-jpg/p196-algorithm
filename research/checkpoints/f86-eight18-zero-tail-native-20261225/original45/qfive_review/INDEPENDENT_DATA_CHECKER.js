function verifyQNineExclusionIndependent(input, fingerprint, utf8) {
  const f=input.files, checks=[], measured={};
  const ck=(name,passed,detail)=>checks.push({name,passed:passed===true,...(detail===undefined?{}:{detail})});
  const J=p=>JSON.parse(f[p]), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ws=s=>s.replace(/\s+/g,""), own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const H=p=>measured[p]||(measured[p]=fingerprint(f[p]));
  const imports=s=>s.split("\n").filter(l=>/^import /.test(l)).flatMap(l=>l.slice(7).trim().split(/\s+/));
  const typeOf=(s,n)=>{const k=s.indexOf("theorem "+n);if(k<0)throw Error("Missing theorem "+n);return s.slice(k+("theorem "+n).length,s.indexOf(" := by",k));};
  const auditType=s=>{const k=s.indexOf("\nexample");return s.slice(k+8,s.indexOf(" := by",k));};
  const defOf=(s,n)=>{const k=s.indexOf("def "+n);if(k<0)throw Error("Missing definition "+n);return s.slice(k,s.indexOf("\n\n",k));};
  const tuples=s=>[...s.matchAll(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  const spath="draft/OuterElevenTenEightEighteenQFiveSixSupport.lean.txt",apath="draft/FullTypeAudit.lean.txt";
  const s=f[spath],audit=f[apath],pub=J("PUBLIC_TYPES.json");
  const mod="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport";
  const end="actual196_0001000_ten_eight_eighteen_qfive_six_support";
  const tpath="reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenTenthSupport.lean";
  const ppath="reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineEighteen.lean";
  const tmod="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport";
  const tenth=f[tpath],earlier=f[ppath],st=typeOf(s,end),at=auditType(audit);
  ck("immutable candidate",input.commit.sha==="dd42853afb65d9a117fe4703cc37cbabe97d3c5f");
  ck("sole early parent",eq(input.commit.parents.map(p=>p.sha),["17c65750f2c8186394ba130b1077abf87f92e1bf"]));
  ck("whole tree",input.commit.tree.sha==="e5863dcc4ecce45da18a1a3ada06c56b6c1c2ae7");
  ck("early accepted parent",eq(input.earlyCommit.parents.map(p=>p.sha),["90254ffa0ea44648ca77b440c752143ca6adaf62"]));
  ck("untruncated current packet tree",input.tree.truncated===false&&input.tree.sha==="03709b33ec671c70bd9d068cde2c8e523cc0349a");
  const blobs=input.tree.tree.filter(r=>r.type==="blob"),dirs=input.tree.tree.filter(r=>r.type==="tree");
  ck("85 files 16 directories",blobs.length===85&&dirs.length===16&&input.tree.tree.length===101);
  ck("complete body domain",eq(Object.keys(f).sort(),blobs.map(r=>r.path).sort()));
  for(const r of blobs){
    const h=H(r.path),c=input.coverage[r.path];
    ck("tree.bytes:"+r.path,h.bytes===r.size);
    ck("tree.Git:"+r.path,h.git_blob_sha1===r.sha);
    ck("tree.mode:"+r.path,r.mode==="100644"&&h.mode==="100644");
    ck("coverage.full.identity:"+r.path,c&&c.sha256===h.sha256&&c.git_blob_sha1===h.git_blob_sha1&&c.bytes===h.bytes);
  }
  const early=input.earlyChanges.files,current=input.changes.files,root="research/checkpoints/f86-eight18-qnine-nine-symbolic-exclusion-source-20261225/";
  ck("five early additions",early.length===5&&early.every(r=>r.status==="added"&&r.filename.startsWith(root)));
  ck("eighty final additions",current.length===80&&current.every(r=>r.status==="added"&&r.filename.startsWith(root)));
  ck("no overlapping additions",new Set([...early,...current].map(r=>r.filename)).size===85);
  for(const r of [...early,...current])ck("commit blob:"+r.filename,H(r.filename.slice(root.length)).git_blob_sha1===r.sha);
  for(const [p,excluded,count] of [["SOURCE_MANIFEST.json",["SOURCE_MANIFEST.json","BODY_BINDINGS.json"],83],["BODY_BINDINGS.json",["BODY_BINDINGS.json"],84]]){
    const m=J(p);
    ck("map count:"+p,m.files.length===count);
    ck("map domain:"+p,eq(m.files.map(r=>r.path).sort(),Object.keys(f).filter(n=>!excluded.includes(n)).sort()));
    for(const r of m.files)for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck(p+":"+r.path+":"+k,H(r.path)[k]===r[k]);
  }
  ck("source pinned bytes/SHA",H(spath).bytes===14855&&H(spath).sha256==="3ce0089c5a26ef584ab3cc7aedfe1391ec74836a69309289e69b1a9fc00d249c");
  ck("audit pinned bytes/SHA",H(apath).bytes===3354&&H(apath).sha256==="045c7bc0de8b578828be66cf441cf8782f2107bd1c7b28c8d34b456033509dae");
  ck("source metadata",eq(H(spath),pub.source));
  ck("audit metadata",eq(H(apath),pub.audit));
  ck("source full type initialLF",st===pub.complete_source_type&&st.startsWith("\n"));
  ck("literal full type initialLF",at===pub.complete_literal_audit_type&&at.startsWith("\n"));
  ck("one public endpoint",([...s.matchAll(/^theorem /gm)]).length===1&&pub.endpoint===mod+"."+end);
  ck("one accepted direct import",eq(imports(s),[tmod]));
  ck("one audit import",eq(imports(audit),[mod]));
  const names=[...pub.public_telescope.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(m=>m[1]);
  ck("17 original binders",eq(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  ck("14 original premises",names.filter(x=>!["t","d","L"].includes(x)).length===14&&pub.original_premises===14);
  const tt=typeOf(tenth,"actual196_0001000_ten_eight_eighteen_tenth_support");
  for(const [n,t]of[["accepted",tt],["source",st],["audit",at]])ck("exact telescope:"+n,t.startsWith(pub.public_telescope+" :\n"));
  const branch="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →";
  for(const [n,t]of[["accepted",tt],["source",st],["audit",at]])ck("exact five branch implications:"+n,t.includes(branch));
  for(const bad of [/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^\s*axiom\s/m,/^\s*unsafe\s/m,/^\s*opaque\s/m,/^\s*classical\s/m])ck("forbidden:"+bad.toString(),!bad.test(s)&&!bad.test(audit));
  ck("four bounded options",["set_option maxRecDepth 1024","set_option maxHeartbeats 8000000","set_option Elab.async false","set_option autoImplicit false"].every(x=>s.includes(x)));
  ck("audit exact endpoint application",audit.includes("exact "+mod+"."+end+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  ck("both exact axiom requests",s.includes("#print axioms "+end+"\n")&&audit.includes("#print axioms "+mod+"."+end+"\n"));
  const oldRows=tuples(defOf(tenth,"tenthRows")),newRows=tuples(defOf(s,"thirtyOneRows")),comp=J("EXACT_SUPPORT_COMPARISON.json");
  ck("old33 current31 lengths",oldRows.length===33&&newRows.length===31);
  ck("two precise removals",eq(oldRows.slice(0,31),newRows)&&eq(oldRows.slice(31),[[9,9,5,0],[9,9,6,0]]));
  ck("support metadata matches definitions",eq(oldRows,comp.accepted_rows)&&eq(newRows,comp.current_rows)&&eq(comp.deleted_rows,oldRows.slice(31)));
  ck("audit64 literal tuple occurrences",eq(tuples(at),oldRows.concat(newRows)));
  ck("no existential reachability claim",comp.new_existential_or_reachability_claim===false&&!st.includes("∃"));
  for(let n=0;n<31;n++)ck("retained tuple:"+n,eq(newRows[n],oldRows[n])&&newRows[n][1]!==9);
  const u10="columnSum d L 10",u11="columnSum d L 11",q9="Q (columnSum d L) L 9",q10="Q (columnSum d L) L 10",cut="carry (Q (columnSum d L) L) (L - 10)";
  const list=rs=>"["+rs.map(r=>"("+r.join(", ")+")").join(",")+"]";
  const expectedLiteral=pub.public_telescope+" :\n"+branch+"\n"+
    "(("+u10+", "+q9+", "+q10+", "+cut+") ∈ ("+list(oldRows)+" : List (Nat × Nat × Nat × Nat)) ∧"+
    "("+u10+" = 9 → "+q9+" = 9 → ("+q10+" = 5 ∨ "+q10+" = 6) ∧ "+cut+" = 0)) ∧"+
    "("+u10+" = 9 → "+u11+" ≤ 9) ∧ "+q9+" ≠ 9 ∧ ("+q9+" = 5 ∨ "+q9+" = 6) ∧"+
    "("+u10+", "+q9+", "+q10+", "+cut+") ∈ ("+list(newRows)+" : List (Nat × Nat × Nat × Nat))";
  ck("full independent literal expansion",ws(at)===ws(expectedLiteral));
  ck("old support exact predicate",ws(defOf(tenth,"EighteenTenthSupport"))===ws("def EighteenTenthSupport (w q9 q10 k : Nat) : Prop := (w,q9,q10,k) ∈ tenthRows ∧ (w=9 → q9=9 → (q10=5 ∨ q10=6) ∧ k=0)"));
  ck("new support exact predicate",ws(defOf(s,"ThirtyOneSupport"))===ws("def ThirtyOneSupport (w q9 q10 k : Nat) : Prop := (w,q9,q10,k) ∈ thirtyOneRows"));
  const spec=J("INPUT_SPEC45.json"),orig=J("authority/ORIGINAL_ACCEPTED_INPUTS44.json"),prior=J("reference/three_row/INPUT_SPEC45.json"),ib=J("INPUT_BINDINGS.json"),cl=J("EXACT_SOURCE_CLOSURE.json");
  ck("45 accepted zero pending new1",spec.accepted_inputs===45&&spec.pending_inputs===0&&spec.new_modules===1&&spec.new_endpoints===1&&spec.imports.length===45);
  ck("all44 exact original input records",eq(spec.imports.slice(0,44),orig.imports));
  for(const k of ["imports","providers","original_authority","supplemental_accepted_tenth","original44","standard_imports"])ck("prior45 entire authority field:"+k,eq(spec[k],prior[k]));
  ck("whole44 manifest pin",H("authority/ORIGINAL_ACCEPTED_INPUTS44.json").sha256===spec.original44.sha256&&H("authority/ORIGINAL_ACCEPTED_INPUTS44.json").bytes===spec.original44.bytes);
  ck("45 source/object binding rows",ib.source_rows.length===45&&ib.object_rows.length===45);
  for(const r of spec.imports){
    const sr=ib.source_rows.find(x=>x.module===r.module),ob=ib.object_rows.find(x=>x.module===r.module),h=H(sr.file);
    ck("accepted source bytes:"+r.module,h.bytes===r.source.bytes&&h.bytes===sr.bytes);
    ck("accepted source SHA:"+r.module,h.sha256===r.source.sha256&&h.sha256===sr.sha256);
    ck("accepted source Git:"+r.module,h.git_blob_sha1===sr.git_blob_sha1);
    ck("accepted copy mode:"+r.module,sr.mode==="100644");
    ck("accepted object provider:"+r.module,eq(ob.object,r.object));
    ck("accepted source provider:"+r.module,eq(ob.source,r.source));
    ck("accepted full admission:"+r.module,eq(ob.original_acceptance,r.original_acceptance));
    ck("accepted trace or absence:"+r.module,eq(ob.trace,own(r,"trace")?r.trace:{field_absent_in_original_record:true}));
    ck("accepted key or absence:"+r.module,eq(ob.canonical_replay_key,own(r,"canonical_replay_key")?r.canonical_replay_key:{field_absent_in_original_record:true}));
    ck("parsed exact source imports:"+r.module,eq(imports(f[sr.file]),r.imports)&&eq(cl.graph[r.module],r.imports));
    const cb=cl.source_bindings[r.module];
    ck("graph source exact binding:"+r.module,cb.sha256===h.sha256&&cb.git_blob_sha1===h.git_blob_sha1&&cb.bytes===h.bytes);
  }
  const graph={};for(const r of spec.imports)graph[r.module]=imports(f[ib.source_rows.find(x=>x.module===r.module).file]);graph[mod]=imports(s);
  const edges=Object.entries(graph).flatMap(([from,imp])=>imp.map(to=>({from,to,kind:to==="Std"?"standard":"project"})));
  ck("full graph reconstructed",eq(graph,cl.graph));
  ck("82 project and5 Std edges exact",eq(edges,cl.edges)&&edges.filter(r=>r.kind==="project").length===82&&edges.filter(r=>r.kind==="standard").length===5);
  ck("46 nodes exact",Object.keys(graph).length===46&&cl.nodes===46);
  const visiting=new Set(),done=new Set();let acyclic=true;
  function visit(m){if(m==="Std")return;if(visiting.has(m)){acyclic=false;return;}if(done.has(m))return;if(!graph[m]){acyclic=false;return;}visiting.add(m);for(const k of graph[m])visit(k);visiting.delete(m);done.add(m);}
  visit(mod);ck("all46 reachable acyclic",acyclic&&done.size===46&&eq([...done].sort(),cl.reachable_nodes));
  ck("no pending ThreeRow dependency",!Object.keys(graph).some(x=>/Twelfth|ThreeRow/.test(x)));
  const accepted=J("authority/TENTH_ROOT_ACCEPTANCE.json"),sup=spec.supplemental_accepted_tenth,rpin=sup.original_acceptance.root_acceptance;
  ck("actual accepted rootcommit",rpin.commit==="90254ffa0ea44648ca77b440c752143ca6adaf62"&&input.acceptedCommit.sha===rpin.commit);
  ck("actual accepted receipt bytes",H("authority/TENTH_ROOT_ACCEPTANCE.json").sha256===rpin.sha256&&H("authority/TENTH_ROOT_ACCEPTANCE.json").git_blob_sha1===rpin.git_blob_sha1);
  ck("accepted receipt actual addition",input.acceptedChanges.files.some(x=>x.filename===rpin.path&&x.sha===rpin.git_blob_sha1&&x.status==="added"));
  ck("genuine accepted Tenth status",accepted.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT");
  for(const [role,path] of [["source",tpath],["audit","reference/accepted_tenth/FullTypeAudit.lean.txt"]])for(const k of ["bytes","sha256","git_blob_sha1"])ck("acceptedTenth "+role+" "+k,accepted[role][k]===H(path)[k]);
  ck("accepted Tenth original object",sup.object.bytes===2828440&&sup.object.sha256==="ccc8fe55290b887ff464d02516c394dc522d755379d8bc5c6d1c409cc0b6638e"&&sup.object.git_blob==="898ec78c7ea88aa3a354d0004eb296a8a08e380d"&&accepted.object.sha256===sup.object.sha256&&accepted.object.git_blob_sha1===sup.object.git_blob);
  ck("accepted Tenth modes and nulls",sup.source.original_mode===420&&sup.object.original_mode===420&&sup.trace===null&&sup.canonical_replay_key===null);
  ck("accepted original three stages",accepted.original_stage_commands.length===3&&eq(accepted.original_stage_commands.map(x=>x.stage),["compile","official_replay","imported_audit"])&&accepted.original_stage_commands.every(x=>x.returncode===0&&x.status==="passed"));
  ck("accepted standard axioms",Object.values(accepted.endpoint_axioms).every(x=>eq([...x].sort(),["Classical.choice","Quot.sound","propext"].sort())));
  ck("accepted complete source/literal types",ws(accepted.full_declaration).endsWith(ws(tt))&&ws(accepted.full_literal_audit_type)===ws(auditType(f["reference/accepted_tenth/FullTypeAudit.lean.txt"])));
  ck("accepted limitations and original nulls retained",accepted.qualifications.some(x=>x.includes("Full expanded-member CRC"))&&accepted.original_compiler_binary_sha256===null&&accepted.trace_sha256===null&&accepted.canonical_replay_key===null);
  const composition=J("SOURCE_COMPOSITION.json");
  ck("six theorem plus one definition exact copies",composition.copies.length===7&&composition.copied_private_theorems===6&&composition.copied_private_definitions===1);
  for(const c of composition.copies){
    const p=f[c.provider_file],b=fingerprint(c.body);
    ck("copy provider:"+c.name,p.includes(c.body));
    ck("copy new:"+c.name,s.includes(c.body));
    ck("copy complete hash:"+c.name,b.bytes===c.bytes&&b.sha256===c.sha256&&b.git_blob_sha1===c.git_blob_sha1);
    ck("copy provider source:"+c.name,H(c.provider_file).sha256===c.provider_source.sha256);
    ck("copy UTF8 offsets:"+c.name,utf8(p.slice(0,p.indexOf(c.body))).length===c.provider_utf8&&utf8(s.slice(0,s.indexOf(c.body))).length===c.target_utf8);
  }
  const apis=J("API_BINDINGS.json").apis;ck("16 exact APIs",apis.length===16);
  for(const a of apis){const p=f[a.provider_source.file];ck("API exact text:"+a.called_as,p.slice(a.start_utf16,a.start_utf16+a.header.length)===a.header);ck("API complete provider:"+a.called_as,H(a.provider_source.file).sha256===a.provider_source.sha256&&H(a.provider_source.file).git_blob_sha1===a.provider_source.git_blob_sha1);ck("API header hash:"+a.called_as,fingerprint(a.header).sha256===a.header_sha256);ck("API UTF8 offset:"+a.called_as,utf8(p.slice(0,a.start_utf16)).length===a.start_utf8);}
  const decls=[...s.matchAll(/^(?:(private) )?(theorem|def) ([A-Za-z0-9_']+)/gm)].map(m=>({name:m[3],kind:m[2],visibility:m[1]?"private":"public",offset:m.index,header:s.slice(m.index,s.indexOf(" :=",m.index))}));
  const pd=J("PROOF_TYPES.json");ck("21 complete declarations",decls.length===21&&pd.declarations.length===21);
  ck("18 theorems3 definitions",decls.filter(x=>x.kind==="theorem").length===18&&decls.filter(x=>x.kind==="def").length===3);
  for(let i=0;i<decls.length;i++){const d=decls[i],e=pd.declarations[i];ck("declaration shape:"+d.name,d.name===e.name&&d.kind===e.kind&&d.visibility===e.visibility);ck("declaration header:"+d.name,d.header===e.header);ck("declaration UTF8/hash:"+d.name,utf8(s.slice(0,d.offset)).length===e.start_utf8&&fingerprint(d.header).sha256===e.sha256);}
  ck("one SAME accepted witness",s.split(":= hEarlier").length-1===1&&s.includes("_a, p, V, W, _ha, hp, hV, hWV, _hLW, _hGrowA, hGrowP, _hAP, hPU,"));
  ck("canonical same p admissibility",s.includes("NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp"));
  ck("accepted full P to U active equality",earlier.includes("(∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i)"));
  ck("width from accepted same history",earlier.includes("15 ≤ V ∧ W = V + 1 ∧ L = W + 1")&&s.includes("have hW : 16 ≤ W := width_sixteen V W hV hWV"));
  ck("incoming emission same P",s.includes("grow_step P W 10 hi11 hP hGrowP")&&s.includes("hPU 11 (Nat.lt_trans hi11 (Nat.lt_succ_self W))"));
  ck("actual U11 cut12 join",s.includes("high_step U L 11 hi11 hU")&&s.includes("hU11 (row_bit U L hU (L - 12) (Nat.sub_le L 12)) hUHigh11"));
  ck("actual T reflected cut11",s.includes("high_step (T U L) L 11 hi11 hT")&&s.includes("have hTHigh11 : carry (T U L) (L - 11) = 0"));
  ck("actual R10 Q10 equations",s.includes("have hR10 : R U L 10 = 1")&&s.includes("ng_step (R U L) L 10 hi10 hR hcR"));
  ck("same accepted contradiction",s.includes("have hAllowed := (hOld.2 hUten hQnine).1"));
  ck("structural list APIs",s.includes("List.mem_append.mp hm")&&s.includes("List.mem_cons.mp hbad")&&s.includes("List.mem_singleton.mp hlast"));
  ck("Q9 is tuple second projection",s.includes("congrArg (fun x : Nat × Nat × Nat × Nat => x.2.1) heq"));
  const claim=J("ACTUAL_TASK_CLAIM.json");
  ck("historical root64 f1 task",claim.task.taskId==="p196-r64-eight18-qnine-nine-symbolic-exclusion"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===1);
  ck("not a live lease check",claim.authority.includes("not a fresh live lease check"));
  ck("current proof uncompiled",J("FINAL_STATUS.json").status==="SOURCE_ONLY_UNCOMPILED"&&J("READINESS.json").native_admission==="NONE");
  const initial=J("history/AUTHOR_CHECKER_INITIAL_REPORT.json"),corr=J("history/AUTHOR_CHECKER_CORRECTION.json"),author=J("AUTHOR_DATA_CHECKS.json");
  ck("initial author DATA expectation failures preserved",initial.failed.length===3&&corr.proof_execution===0&&corr.model_execution===0);
  ck("corrected author report independent status not claimed",author.status==="PASS_AUTHOR_DATA_ONLY"&&author.failed.length===0&&author.check_count===1029&&f["AUTHOR_DATA_CHECKER.js"]===corr.after);
  for(const r of J("REUSE_BINDINGS.json").retained_bodies){const h=H(r.path);ck("declared complete historical reuse:"+r.path,h.bytes===r.origin.bytes&&h.sha256===r.origin.sha256&&h.git_blob_sha1===r.origin.git_blob_sha1);}
  const nativeApproval=J("authority/TENTH_NATIVE_CONTROL_REVIEW.json"),sourceApproval=J("authority/TENTH_SOURCE_REVIEW.json");
  ck("root independently approved original44 entire manifest",nativeApproval.approved_immutable_input_sha256["accepted_imports.json"]===H("authority/ORIGINAL_ACCEPTED_INPUTS44.json").sha256);
  ck("root source review hash joins",accepted.source_authority.source_review_sha256===H("authority/TENTH_SOURCE_REVIEW.json").sha256);
  ck("root controls review hash joins",accepted.original_native_controls.control_review_sha256===H("authority/TENTH_NATIVE_CONTROL_REVIEW.json").sha256);
  ck("accepted Tenth source approval exact source",sourceApproval.status==="PASS_UNCOMPILED"&&sourceApproval.source.sha256===H(tpath).sha256&&sourceApproval.audit.sha256===H("reference/accepted_tenth/FullTypeAudit.lean.txt").sha256);
  ck("source approval exact types modulo stated initial LF",sourceApproval.complete_source_type===tt.replace(/^\n/,"")&&sourceApproval.complete_literal_audit_type===auditType(f["reference/accepted_tenth/FullTypeAudit.lean.txt"]).replace(/^\n/,""));
  ck("accepted Tenth genuine control status",nativeApproval.status==="PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE");
  ck("accepted original run identity",accepted.original_run.run_id===51925860684&&accepted.original_run.job_id===160543566460&&accepted.original_run.attempt===1&&accepted.original_run.head==="c6de548c2a708b6396e4b6ad13a557afb29feaf6");
  ck("all original record qualifications retained",accepted.preservation.symlink_modes_originally_absent===12&&accepted.original_unknown_runtime_fields_preserved===true);
  for(const d of dirs)ck("actual subtree mode:"+d.path,d.mode==="040000");
  const failed=checks.filter(r=>!r.passed);
  return {schema:1,status:failed.length?"FAILED_INDEPENDENT_DATA":"PASS_INDEPENDENT_DATA",check_count:checks.length,failed,checks,measured,source_type:st,literal_audit_type:at,scope:{accepted_inputs:45,pending_inputs:0,new_modules:1,endpoints:1,nodes:46,project_edges:82,standard_edges:5},qualification:"Independent DATA/text/hash/graph/structural-list checks and a separately recorded whole mathematical/API review. No Lean, finite model, author checker, native helper/controller, provider original or ref execution."};
}
