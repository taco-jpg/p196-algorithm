// Data-only validation of frozen source and interface evidence.
function utf8(s){let a=[];for(let c of s){let n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|n>>6,128|n&63);else if(n<65536)a.push(224|n>>12,128|n>>6&63,128|n&63);else a.push(240|n>>18,128|n>>12&63,128|n>>6&63,128|n&63);}return a;}
function sha256(s){const D=utf8(s),n=D.length,K=[],H=[],P={};for(let c=2;K.length<64;c++)if(!P[c]){for(let j=c;j<400;j+=c)P[j]=true;if(H.length<8)H.push(Math.sqrt(c)*4294967296|0);K.push(Math.pow(c,1/3)*4294967296|0);}D.push(128);while(D.length%64!==56)D.push(0);for(let i=3;i>=0;i--)D.push(Math.floor(n/536870912)>>>i*8&255);for(let i=3;i>=0;i--)D.push(n*8>>>i*8&255);const R=(x,k)=>x>>>k|x<<32-k;for(let p=0;p<D.length;p+=64){let W=[];for(let i=0;i<16;i++)W[i]=D[p+4*i]<<24|D[p+4*i+1]<<16|D[p+4*i+2]<<8|D[p+4*i+3];for(let i=16;i<64;i++){let x=W[i-15],y=W[i-2];W[i]=W[i-16]+(R(x,7)^R(x,18)^x>>>3)+W[i-7]+(R(y,17)^R(y,19)^y>>>10)|0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){let t=h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^((~e)&g))+K[i]+W[i]|0,u=(R(a,2)^R(a,13)^R(a,22))+((a&b)^(a&c)^(b&c))|0;h=g;g=f;f=e;e=d+t|0;d=c;c=b;b=a;a=t+u|0;}[a,b,c,d,e,f,g,h].forEach((x,i)=>H[i]=H[i]+x|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

function validateIndependent(input) {
 const checks=[];function check(id,ok){checks.push({id,passed:!!ok});if(!ok)throw Error(id);}
 const fs=input.files,m=JSON.parse(fs["manifest.json"]),r=JSON.parse(fs["endpoint_registry.json"]),d=JSON.parse(fs["dependency_bindings.json"]),core=JSON.parse(input.accepted_core_text);
 check("current_immutable_commit",input.author_commit==="c56e5ce05ef8b1764d812bf3ceacba7f21d48d28");
 check("current_immutable_tree",input.author_tree==="5e1ccfa86a33fcf3c19555111ae2ce9337c1c4cd"&&input.source_subtree==="e889a6b5b7d273a0c199c362cb4ee9701addbf85");
 const blobs=input.tree.filter(x=>x.type==="blob");check("27_exact_files",blobs.length===27&&Object.keys(fs).length===27);
 check("204807_utf8_bytes",Object.values(fs).reduce((n,t)=>n+utf8(t).length,0)===204807);
 check("safe_unique_paths",new Set(blobs.map(x=>x.path)).size===27&&blobs.every(x=>x.mode==="100644"&&!x.path.startsWith("/")&&!x.path.split("/").includes("..")));
 for(const f of blobs){const rb=input.readbacks.find(x=>x.path===f.path);check("current_tree_pin:"+f.path,rb&&rb.git_blob===f.sha&&utf8(fs[f.path]).length===f.size&&sha256(fs[f.path])===rb.sha256);}
 check("accepted426_core_exact",sha256(input.accepted_core_text)==="4bbd2eb62408512c3e6bf7e4a3afb64ae226ccf250d01b18b692519b65a3832d"&&core.pairs.length===426);
 check("two_modules_five_endpoints",m.module_count===2&&m.endpoint_count===5&&r.module_count===2&&r.endpoint_count===5);
 check("dependency_binding_pin",sha256(fs["dependency_bindings.json"])===m.dependency_bindings_sha256);
 check("registry_pin",sha256(fs["endpoint_registry.json"])===m.endpoint_registry_sha256);
 for(const row of m.modules){const t=fs[row.path], rr=r.modules.find(x=>x.module===row.module);check("source:"+row.module,sha256(t)===row.source_sha256&&utf8(t).length===row.bytes);check("imports:"+row.module,JSON.stringify(Array.from(t.matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]))===JSON.stringify(row.imports));check("registry:"+row.module,rr&&rr.source_sha256===row.source_sha256&&rr.source_path===row.path&&JSON.stringify(rr.endpoints)===JSON.stringify(row.endpoints));check("prints:"+row.module,JSON.stringify(Array.from(t.matchAll(/^#print axioms (\S+)\s*$/gm),x=>"UniformCapLeftTailDynamics."+x[1]))===JSON.stringify(row.endpoints));check("no_proof_escape:"+row.module,!/(^|\s)(sorry|admit|native_decide|unsafe)(\s|$)|^\s*(?:private\s+)?axiom\s|run_tac|by_contra|conv_lhs/m.test(t));check("accounting_namespace:"+row.module,t.includes("open N76UniformCapAccounting"));check("outside_accepted426:"+row.module,!core.pairs.some(x=>x.module===row.module));}
 for(const p of d.accepted_source_object_pairs){const q=core.pairs.find(x=>x.module===p.module);check("accepted_tuple:"+p.module,q&&q.source_sha256===p.source_sha256&&q.object_sha256===p.object_sha256&&JSON.stringify(q.imports)===JSON.stringify(p.imports));check("accepted_source:"+p.module,sha256(fs[p.source_snapshot])===p.source_sha256);}
 for(const p of d.pending_source_interfaces){check("pending_source:"+p.module,sha256(fs[p.source_snapshot])===p.source_sha256&&!core.pairs.some(x=>x.module===p.module));}
 check("prior_review58be",sha256(fs[d.prior_head10_review.path])==="58be1c41cbf0ae3b5ce08d9d212501d3b678c55bff2a90e37f61ede9f2443953");
 const raw=fs["RootEightPhaseThirtyThreeTerminal.lean"],physical=fs["RootEightPhaseTwentyNineTenPenultimate.lean"],old=fs["history/RootEightPhaseThirtyThreeTerminal.4abc.lean.txt"],ref=JSON.parse(fs["history/inverse_reuse_refactor.json"]);
 check("original_raw_retained",sha256(old)===ref.before_source_sha256&&ref.before_source_sha256==="4abcad7e842e8ca4cdd2610f3ec3fb864f279f451b7839c166284ebd5d8f0585");
 check("successor_raw_pin",sha256(raw)===ref.after_source_sha256&&ref.after_source_sha256==="5d3cba3632043bb15f4c5c1860f435d62faa5e4f76cf5287f5d8e4be9eab2f2d");
 check("physical_unchanged",sha256(physical)===ref.physical_source_unchanged&&ref.physical_source_unchanged==="15c3c0a2f99bdb50dcf03e4654a9cad779335c976efb0395f2b5fbfc6b249a0c");
 check("no_refactor_failure_invented",ref.observed_compile_failure===false&&ref.proof_calls===0);
 for(const [name,header] of Object.entries(input.original_public_headers)){const a=raw.indexOf("theorem "+name),b=raw.indexOf(":= by",a);check("public_header_unchanged:"+name,a>=0&&b>a&&raw.slice(a,b+2)===header);}
 const api=fs["dependency/RootEightPhaseFourteenPenultimate.lean.txt"];
 check("accepted_private_alias_target",raw.includes("`P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPenultimate")&&raw.includes("`UniformCapLeftTailDynamics.PhaseFourteenPenultimate.aligned_previous_inverse")&&api.includes("private theorem aligned_previous_inverse"));
 check("actual_inlet_zero_quotient",raw.includes("(X.getLastD 0+exitCarry X.dropLast 0)/10=c")&&raw.includes("hXq hv"));
 check("true_shifted_inlets",raw.includes("phase14_shifted_last Y 1 c")&&physical.includes("phase14_shifted_last R 0 (u/10)"));
 check("domain_calls_same_Q",raw.includes("returning_left_domain (0 : Fin 2) Q h (33 : Fin 228)")&&raw.includes("returning_left_domain (0 : Fin 2) Q h (34 : Fin 228)"));
 function literalTable(name){const t=fs["dependency/DomainData.lean.txt"],s=t.indexOf("private def "+name+" :"),a=t.indexOf("[",s);let depth=0;for(let i=a;i<t.length;i++){if(t[i]==="[")depth++;if(t[i]==="]"&&--depth===0)return JSON.parse(t.slice(a,i+1).replace(/,\s*]/g,"]"));}throw Error("Missing literal table "+name);}
 const fw=literalTable("forward0"),bw=literalTable("backward0");
 check("existing_D33_literal_rows",JSON.stringify(bw[33])==="[12,16]"&&[12,16].every(x=>fw[33].includes(x)));
 check("existing_D34_literal_rows",JSON.stringify(bw[34])==="[5,14]"&&[5,14].every(x=>fw[34].includes(x)));
 check("same_actual_X_dropLast_transport",physical.includes("have hdrop31 : (Q 31).dropLast=X")&&physical.includes("rw [hrow31,List.dropLast_concat]"));
 check("both_terminal_restrictions_retained",physical.includes("(Q 29).getLastD 0=12 →")&&physical.includes("(Q 29).getLastD 0=17 →"));
 return {schema:"p196-independent-source-data-validation/v1",status:"PASS",execution_context:"CLOUD_V8_DATA_ONLY_NATIVE_OFFLINE",check_count:checks.length,checks,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,object_reads:0,accepted_proof_replays:0,scope:"Source, immutable text bindings, accepted API tuples, existing literal-domain rows, and statement-preserving refactor checks only. No Lean elaboration or new domain computation."};
}
