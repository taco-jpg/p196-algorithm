function reviewQ17EightSource(input,H){
 const F=input.files,E=input.evidence,checks=[],names=new Set();
 const add=(name,pass)=>{if(names.has(name))throw Error("duplicate check "+name);names.add(name);checks.push({name,pass:!!pass});};
 const same=(a,b)=>H.canon(a)===H.canon(b),json=p=>JSON.parse(F[p]);
 const id=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 const fp=s=>H.fingerprint(s),blob=(s,start,bytes)=>{let p=start,n=0;for(const c of s.slice(start)){if(n===bytes)break;n+=H.utf8(c).length;p+=c.length;if(n>bytes)throw Error("UTF8 boundary");}if(n!==bytes)throw Error("short span");return s.slice(start,p);};
 const decl=(s,n)=>{if(!/^[A-Za-z0-9_]+$/.test(n))throw Error("unexpected declaration name");const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);return m?m.index:-1;};
 const T=json("EXACT_ENDPOINT_CONTRACT.json"),scope=json("SOURCE_SCOPE.json"),comp=json("SOURCE_COMPOSITION.json"),closure=json("EXACT_SOURCE_CLOSURE.json");
 const source=F[T.source.file],audit=F[T.audit.file],tree=E.packet.tree.filter(x=>x.type==="blob"),actual=new Map(tree.map(x=>[x.path,x]));
 const candidate="a66738c25b2d3d10824b0867a2bdba6f0846bcda",root="research/checkpoints/f86-fourteen-three-nine-q17-eight-continuation-source-20261225";
 add("candidate raw commit",E.commit.sha===candidate&&E.commit.tree.sha==="0925b88fc198e4bf617e0318305f2519537f54b3"&&same(E.commit.parents.map(x=>x.sha),["e18430e7c175f7f95ace0e16d31d98a59188c02a"]));
 add("complete packet",E.packet.sha==="39325f45bb4856ff52007fd064af4c84005c32a2"&&!E.packet.truncated&&tree.length===309);
 let parent=E.commit.tree.sha;
 for(const [i,s]of E.spine.entries()){add("actual path spine "+i,s.raw_tree.sha===parent&&!s.raw_tree.truncated&&s.raw_tree.tree.some(x=>same(x,s.selected))&&s.selected.type==="tree");parent=s.selected.sha;}
 add("actual packet under commit",parent===E.packet.sha);
 add("reconstructed packet",H.buildGitTree(tree.map(x=>({path:x.path,mode:x.mode,bytes:x.size,git_blob_sha1:x.sha})),H).sha===E.packet.sha);
 const manifest=json("SOURCE_MANIFEST.json"),bindings=json("BODY_BINDINGS.json");
 add("manifest308",manifest.rows.length===308&&manifest.files===308);
 add("body307 coverage",bindings.rows.length===307&&bindings.complete_whole_texts===132&&bindings.identity_only_reuses===175);
 for(const r of manifest.rows){const a=actual.get(r.path);add("physical leaf "+r.path,!!a&&a.sha===r.git_blob_sha1&&a.mode===r.mode&&a.size===r.bytes);}
 for(const [p,s]of Object.entries(F)){const a=actual.get(p);if(a)add("whole body "+p,fp(s).git_blob_sha1===a.sha&&fp(s).bytes===a.size&&a.mode==="100644");}
 const before=E.early_packet.tree.filter(x=>x.type==="blob"),oldPaths=new Set(before.map(x=>x.path));
 add("early51",before.length===51);
 for(const r of before){const a=actual.get(r.path);add("unchanged e184 "+r.path,!!a&&a.sha===r.sha&&a.size===r.size&&a.mode===r.mode);}
 const expectedAdded=tree.filter(x=>!oldPaths.has(x.path)).map(x=>[root+"/"+x.path,"added"]).sort();
 add("exact258 additions",expectedAdded.length===258&&E.delta.files.length===258&&same(expectedAdded,E.delta.files.map(x=>[x.filename,x.status]).sort()));
 add("source identity",id(fp(source),T.source)&&T.source.bytes===130473&&T.source.sha256==="c2c1ff5d0c0a29d0641fb09894d63d437ef0e5709862792cf800c90e7d8c7270");
 add("audit identity",id(fp(audit),T.audit)&&T.audit.bytes===18071&&T.audit.sha256==="c488d4dbce42bbbd2e9a3e1323e055f1ad072950218a8003cc6615deeab4f7f7");
 const short=T.endpoint.split(".").pop(),publicStart=decl(source,short),publicPart=source.slice(publicStart),delim=" := by\n";
 const sourceType=publicPart.slice(("theorem "+short).length,publicPart.indexOf(delim));
 add("complete source type exact",sourceType===T.complete_source_type);
 const example=audit.indexOf("example"),literalType=audit.slice(example+"example".length,audit.indexOf(delim,example));
 add("complete literal type exact",example>=0&&literalType===T.complete_literal_audit_type);
 const prior=json("case_review/INDEPENDENT_SOURCE_REVIEW.json"),priorTel=typeof prior.public_telescope==="string"?prior.public_telescope:prior.public_telescope.text;
 add("original telescope exact serialization",T.public_telescope===priorTel+" :\n"&&sourceType.startsWith(T.public_telescope));
 add("original17/14/five",T.original_binders===17&&T.original_premises===14&&T.original_conclusion_implications===5&&scope.original_binders===17&&scope.original_premises===14&&scope.original_conclusion_implications===5);
 add("no additional public premise",Array.isArray(T.additional_public_premises)&&T.additional_public_premises.length===0&&scope.additional_public_premises.length===0&&scope.public_added_width_carry_witness_or_realizability_premises.length===0);
 add("complete prior source retained",T.retained_prior_source_type===prior.complete_source_type&&comp.full_old_Case_conclusion_retained===true);
 add("complete prior literal retained",T.retained_prior_literal_audit_type===prior.complete_literal_audit_type);
 add("prior conclusion proof retained",publicPart.includes("refine ⟨hOld, ?_⟩")&&publicPart.includes("hUfour hUfive hUseven hUeight hUnine"));
 add("no realizability premise or claim",T.no_realizability_assertion===true&&scope.no_realizability_claim===true);
 const rows2=[[2,4,9,0,0,1,1],[3,6,13,8,0,1,1],[3,7,15,12,1,1,1],[4,8,16,14,0,0,1],[4,9,18,17,1,0,0]],rows3=[[4,9,9,9,1,1,0],[5,10,1,3,0,1,0],[5,10,1,4,0,1,1],[5,11,2,5,1,0,0],[5,11,3,8,1,1,1],[6,12,5,12,0,1,1],[6,13,6,13,1,0,0],[6,13,6,14,1,0,1],[7,14,9,9,0,1,0]];
 const section=n=>{const at=source.indexOf("def "+n+" ");return source.slice(at,source.indexOf("\n\n",at));};
 const parsed=s=>[...s.matchAll(/\(x = (\d+) ∧ v = (\d+) ∧ w = (\d+) ∧ q = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+)\)/g)].map(m=>m.slice(1).map(Number));
 add("five exact source rows",same(parsed(section("EightTwoNineteenthRows")),rows2)&&same(T.new_necessary_rows.two,rows2));
 add("nine exact source rows",same(parsed(section("EightThreeNineteenthRows")),rows3)&&same(T.new_necessary_rows.three,rows3));
 const vars=["columnSum d L 19","T (columnSum d L) L 19","R (columnSum d L) L 19","Q (columnSum d L) L 19","carry (columnSum d L) (L - 20)","carry (T (columnSum d L) L) (L - 20)","carry (R (columnSum d L) L) (L - 20)"];
 const literalRow=r=>"("+vars.map((v,i)=>"("+v+") = "+r[i]).join(" ∧ ")+")";
 for(const [i,r]of [...rows2,...rows3].entries())add("literal necessary row "+i,audit.includes(literalRow(r)));
 for(const r of [[7,14,8,17,0,0,0],[6,12,4,9,0,0,0]])add("excluded literal row "+r[0],!audit.includes(literalRow(r)));
 const headers=json("DECLARATION_HEADERS.json"),matches=[...source.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];
 add("declaration61 partition",matches.length===61&&headers.count===61&&headers.private_theorems===58&&headers.definitions===2&&headers.public_theorems===1);
 add("declaration order",same(matches.map(m=>m[3]),headers.headers.map(r=>r.name)));
 for(const r of headers.headers){const at=decl(source,r.name);add("header "+r.name,at===r.char_start&&H.utf8(source.slice(0,at)).length===r.byte_start&&source.slice(at,at+r.header.length)===r.header&&id(fp(r.header),r.header_identity));}
 const copies=json("EXACT_PRIVATE_COPIES.json");
 add("37 exact private copies",copies.count===37&&copies.rows.length===37);
 for(const r of copies.rows){const p=F[r.provider_file],targetAt=decl(source,r.name),providerAt=decl(p,r.name),a=blob(source,targetAt,r.bytes),b=blob(p,providerAt,r.bytes);add("private copy "+r.name,a===b&&id(fp(a),r)&&targetAt===r.target_char_start&&providerAt===r.provider_char_start&&H.utf8(source.slice(0,targetAt)).length===r.target_byte_start&&H.utf8(p.slice(0,providerAt)).length===r.provider_byte_start);}
 const fresh=json("NEW_LEMMA_BINDINGS.json");
 add("21 noncopied private records",fresh.count===21&&fresh.rows.length===21&&fresh.adapted_prefix_count===1&&fresh.other_new_private_count===19&&fresh.peer_private_copy_count===1);
 for(const r of fresh.rows){const at=decl(source,r.name);add("new complete private "+r.name,source.slice(at,at+r.body_text.length)===r.body_text&&id(fp(r.body_text),r)&&at===r.char_start&&H.utf8(source.slice(0,at)).length===r.byte_start);}
 const prefix=comp.adapted_private_prefix,np=prefix.current.slice(prefix.current.indexOf(delim)+delim.length),op=prefix.original_prefix.slice(prefix.original_prefix.indexOf(delim)+delim.length);
 add("adapted actual old prefix",F[prefix.provider_file].includes(prefix.original_prefix)&&source.includes(prefix.current)&&id(fp(prefix.current),prefix.current_identity)&&id(fp(prefix.original_prefix),prefix.original_prefix_identity));
 add("adapted proof prefix exact",np===op+"  exact ⟨hV20, hP17, hA17, hAl18⟩\n"&&!/\bhP18\b/.test(op));
 const api=json("CURRENT_API_BINDINGS.json");
 add("16 current full API headers",api.count===16&&api.headers.length===16);
 for(const [i,r]of api.headers.entries()){const p=F[r.provider_file];add("API "+i,p.slice(r.provider_char_start,r.provider_char_start+r.header.length)===r.header&&H.utf8(p.slice(0,r.provider_char_start)).length===r.provider_byte_start&&id(fp(r.header),r.header_identity)&&id(fp(p),r.provider_identity));}
 const prefixJoin=comp.public_same_history_prefix;
 add("SAME public history prefix",source.includes(prefixJoin.exact_current_text)&&F[prefixJoin.provider_file].includes(prefixJoin.provider_text)&&prefixJoin.provider_text.replace("_hLower18, hIncomingOne","_hLower18, _hIncomingOne")===prefixJoin.exact_current_text);
 add("SAME incoming witnesses",scope.same_actual_A_P_U_history===true&&publicPart.includes("(columnSum p W) (columnSum d L) W L hPad hUad hTad hRad hW22 hLW"));
 add("SAME future witness",scope.same_actual_Q_B_C_D_history===true&&publicPart.includes("(Q (columnSum d L) L) L hQad hBad")&&publicPart.includes("hg h0 h1 hSmall hQ18ten hq19 hq20 hQl19one hBl19 hCl19"));
 add("peer exact helper",source.includes(F["peer_future_helper/HELPER.lean.txt"])&&fp(F["peer_future_helper/HELPER.lean.txt"]).sha256==="77012eb052a54edc11c387710f8f9808651ffa79624e26332e6bfe56a0069693"&&comp.peer_private_helper.author==="/root/audit_existing");
 add("generic mirror reuse",comp.generic_reuse.index===21&&comp.generic_reuse.call_count===1&&comp.generic_reuse.proof_rederived===false&&source.split(comp.generic_reuse.theorem).length-1===1);
 add("strengthening exact Root review",E.root_seven_check.status==="PASS_ROOT_EXACT_Q17_EIGHT_FIVE_PLUS_TEN_STRENGTHENING_SOURCE_ONLY"&&E.root_seven_check.check_count===40&&E.root_seven_check.checks.length===40&&E.root_seven_check.checks.every(x=>x.pass===true));
 add("six zero exact Root review",E.root_six_check.status==="PASS_ROOT_Q17_SIX_ZERO_STRENGTHENING"&&E.root_six_check.failed.length===0&&E.root_six_check.check_count===40);
 const graph={...E.accepted_and_case_graph,[T.module]:[closure.pending_source.module]};
 add("exact61 graph",same(graph,closure.graph)&&Object.keys(graph).length===61&&closure.accepted_inputs===59&&closure.pending_dependencies===1&&closure.new_modules===1&&closure.endpoints===1);
 add("graph98/5 edges",Object.values(graph).flat().filter(x=>x!=="Std").length===98&&Object.values(graph).flat().filter(x=>x==="Std").length===5);
 const visited=new Set(),active=new Set();let acyclic=true;
 function visit(n){if(n==="Std"||visited.has(n))return;if(active.has(n)||!graph[n]){acyclic=false;return;}active.add(n);for(const k of graph[n])visit(k);active.delete(n);visited.add(n);}
 visit(T.module);add("closed acyclic cone",acyclic&&visited.size===61);
 add("actual imports",same([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[closure.pending_source.module])&&same([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[T.module]));
 add("accepted manifest current",fp(F[closure.accepted_manifest.file]).sha256==="023fe192ecf6b2234291d5ab29f62b54fd2a3adfe8c8aecd6c357bf636a529fa");
 add("pending current source exact",id(fp(F[closure.pending_source.file]),closure.pending_source)&&closure.pending_source.commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e");
 add("no native admission",scope.current_native_acceptance===null&&scope.current_new_object===null&&closure.native_admission_inferred===false);
 add("no axioms or admissions",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b/.test(source)&&!/^\s*(?:private\s+)?axiom\b/m.test(source));
 const report=json("AUTHOR_DATA_CHECKS.json");
 add("exact2246 reproduced report",E.author_reproduction.check_count===2246&&E.author_reproduction.exact_serialized_report&&report.check_count===2246&&report.failed.length===0&&report.checks.every(x=>x.pass===true));
 add("current source sidecar",E.sidecar.status==="PASS_COMPLETE_SOURCE_PUBLICATION_READBACK"&&E.sidecar.candidate.commit===candidate&&E.sidecar.expected_rows.length===309&&E.sidecar.source_compiled===false&&E.sidecar.native_acceptance===null);
 add("sidecar raw parent",E.sidecar_commit.parents.length===1&&E.sidecar_commit.parents[0].sha===candidate);
 const pr=E.publication_report;
 add("recorded1769 publication checks",pr.check_count===1769&&pr.checks.length===1769&&Array.isArray(pr.failed)&&pr.failed.length===0&&pr.checks.every(x=>x.pass===true));
 add("second actual Case failure preserved",E.current_failure.head==="86e15a7ed775a4e9324c935e6a8ca48d071bf9ac"&&E.current_failure.native_acceptance===false&&E.current_failure.known_failure.returncode===124&&E.current_failure.known_failure.timeout===true);
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_Q17_EIGHT_SOURCE_DATA":"FAILED_INDEPENDENT_Q17_EIGHT_SOURCE_DATA",candidate,check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),scope:{accepted_inputs:59,pending_dependencies:1,new_modules:1,endpoints:1,total_nodes:61,project_edges:98,standard_edges:5,original_binders:17,original_premises:14,original_conclusion_implications:5,additional_public_premises:0},source:fp(source),audit:fp(audit),compiled:false,native_acceptance:null,execution:{pure_DATA:true,Lean:false,native:false,original_endpoint:false,model:false,project_helper:false,ref:false},qualification:"Structural DATA complements complete mathematical proof reading; it is not Lean compilation or proof of global P196."};
}