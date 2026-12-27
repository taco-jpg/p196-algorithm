"use strict";
function verifyOldestGrowingFirstBitZero(x) {
 const U=Function(x.utility.body+";return P196RawDataBytes;")(),checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s/g,"");
 const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const hash=(name,body,record)=>{const r=U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));for(const k of ["bytes","computed_git_blob","sha256"])ck(name+" "+k,r[k]===record[k]);};
 const by=new Map(x.files.map(f=>[f.path,f])),kind=k=>x.files.find(f=>f.kind===k);
 function args(h){let i=h.indexOf("\n"),out=[];for(;;){while(i<h.length&&/\s/.test(h[i]))i++;if(h[i]!=="(")break;const start=++i;let depth=1;for(;i<h.length;i++){if(h[i]==="(")depth++;if(h[i]===")")depth--;if(!depth)break;}out.push(...h.slice(start,i).split(":")[0].trim().split(/\s+/));i++;}return out;}
 function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);}
 function publicHeaders(s){return [...s.matchAll(/^theorem\s+[A-Za-z_][A-Za-z0-9_']*[\s\S]*? := by/gm)].map(m=>m[0]);}
 function codeOnly(s){let out="",depth=0,line=false,string=false;for(let i=0;i<s.length;i++){const a=s[i],b=s[i+1];if(line){if(a==="\n"){line=false;out+="\n";}continue;}if(depth){if(a==="/"&&b==="-"){depth++;i++;}else if(a==="-"&&b==="/"){depth--;i++;}else if(a==="\n")out+="\n";continue;}if(string){if(a==="\\"){i++;continue;}if(a==='"')string=false;continue;}if(a==='"'){string=true;continue;}if(a==="-"&&b==="-"){line=true;i++;continue;}if(a==="/"&&b==="-"){depth=1;i++;continue;}out+=a;}ck("balanced nested comments and strings",depth===0&&!string);return out;}
 hash("byte utility",x.utility.body,x.utility.identity);ck("fixed byte utility",x.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 ck("seven complete packet files",x.files.length===7&&by.size===7);x.files.forEach((f,i)=>hash("packet file"+i,f.body,f));
 const api=JSON.parse(kind("api").body),ty=JSON.parse(kind("types").body),cl=JSON.parse(kind("closure").body),inv=JSON.parse(x.inverse.body);
 const source=kind("source").body,audit=kind("audit").body,prep=kind("private_preparation").body,t=api.target;
 const caller=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
 ck("exact full18 source pin",t.source.computed_git_blob==="1ae8fe8f27a509ce19ee44650ca6d1bda3c43083");
 ck("exact full18 audit pin",t.audit.computed_git_blob==="5760b9b9d3c3e5ce8201e377a4bb28c5de32e8f7");
 ck("scope one full18 endpoint",same(api.scope,{new_modules:1,full_endpoints:1,explicit_arguments:18}));
 ck("original18 caller literal",same(args(t.full_header),caller)&&same(args(ty.parent_full_header),caller)&&same(t.arguments,caller)&&t.arity===18);
 ck("complete source header",source.includes(t.full_header+" := by"));
 ck("complete imported header",audit.includes(t.full_header.replace(/^theorem\s+\S+/,"example")+" := by"));
 ck("exact public types",ty.full_header===t.full_header&&ty.full_imported_header===t.full_header.replace(/^theorem\s+\S+/,"example"));
 ck("full direct application",compact(audit).includes(compact("exact @"+t.endpoint+" "+caller.join(" "))));
 ck("explicit axiom observations",source.includes("#print axioms "+t.endpoint.split(".").pop())&&audit.includes("#print axioms "+t.endpoint));
 ck("no unsupported new proof command",!/\b(sorry|admit|axiom|native_decide)\b/.test(codeOnly(source)));
 ck("one public endpoint",(source.match(/^theorem /gm)||[]).length===1);
 ck("two private canonical declarations",(source.match(/^private theorem /gm)||[]).length===2);
 const modules=new Map(x.sources.map(s=>[s.module,s]));ck("sixty distinct full sources",modules.size===60&&x.sources.length===60);
 x.sources.forEach((s,i)=>{hash("project source"+i,s.body,s);ck("literal imports"+i,same(imports(s.body),s.imports));});
 const edges=x.sources.flatMap(s=>s.imports.filter(m=>m!=="Std").map(m=>({from:s.module,to:m}))),order=new Map(cl.topological_build_order.map((m,i)=>[m,i]));
 ck("exact60/91 graph",cl.project_nodes===60&&cl.project_edges===91&&edges.length===91&&same(edges,cl.edges));
 ck("every import resolved and acyclic",order.size===60&&edges.every(e=>modules.has(e.to)&&order.get(e.to)<order.get(e.from)));
 ck("selected nodes match complete bodies",cl.nodes.length===60&&cl.nodes.every(n=>same({bytes:n.bytes,computed_git_blob:n.computed_git_blob,sha256:n.sha256},{bytes:modules.get(n.module).bytes,computed_git_blob:modules.get(n.module).computed_git_blob,sha256:modules.get(n.module).sha256})));
 ck("one repaired RowID",modules.get("P196Research82.Source35OriginalRowIdentification").computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
 ck("actual has only its two intended imports",same(imports(source),["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestGrowingSevenProfile","P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible"]));
 hash("whole inverse",x.inverse.body,x.inverse.identity);
 ck("complete inverse categories",same(inv.counts,{complete_creation_pairs:7,complete_dependency_overlay_pairs:2,total_complete_pairs:9,header_and_constructor_transforms:4,overlay_positioned_transforms:2,literal_copy_correspondences:3}));
 inv.creation_pairs.forEach((p,i)=>{hash("creation before"+i,p.before,p.before_identity);hash("creation after"+i,p.after,p.after_identity);ck("complete creation"+i,p.origin===""&&p.before===""&&by.get(p.path).body===p.after);});
 inv.transforms.forEach((r,i)=>{ck("header forward"+i,r.before.slice(r.position,r.position+r.old.length)===r.old&&r.before.slice(0,r.position)+r.new+r.before.slice(r.position+r.old.length)===r.after);ck("header inverse"+i,r.after.slice(r.position,r.position+r.new.length)===r.new&&r.after.slice(0,r.position)+r.old+r.after.slice(r.position+r.new.length)===r.before);});
 ck("four actual header and constructor stages",inv.transforms.length===4&&inv.transforms[0].before===ty.parent_full_header&&inv.transforms[1].after===t.full_header&&inv.transforms[2].after===ty.full_imported_header&&source.includes(inv.transforms[3].after));
 const oldNames=inv.transforms[3].before.slice("exact ⟨".length,-1).split(",").map(s=>s.trim()),newNames=inv.transforms[3].after.slice("exact ⟨".length,-1).split(",").map(s=>s.trim());
 ck("all231 old constructor terms retained",oldNames.length===234&&newNames.length===263&&same(newNames.slice(0,234),oldNames));
 ck("first three bundles retained",same(newNames.slice(0,3),["hPrior","hAge","hFirst"]));
 const oldSelected=ty.parent_full_header.slice(ty.parent_full_header.lastIndexOf("\n    (∃ d : Nat → Nat,")),newSelected=t.full_header.slice(t.full_header.lastIndexOf("\n    (∃ d : Nat → Nat,"));
 const oldTerms=retainedTerms(oldSelected),newTerms=retainedTerms(newSelected);
 ck("parsed231to260 complete selected result",oldTerms.length===231&&newTerms.length===260&&same(newTerms.slice(0,231),oldTerms));
 ck("parsed27to35 SAME witnesses",oldTerms.filter(r=>r.kind==="witness").length===27&&newTerms.filter(r=>r.kind==="witness").length===35);
 ck("retained110 is the actual used term",oldTerms[oldNames.slice(3).indexOf("hRetained158")].type==="110 ≤ t");
 ck("retained width22 is actual used term",oldTerms[oldNames.slice(3).indexOf("hSLarge")].type==="22 ≤ S");
 ck("retained canonical s is actual used term",compact(oldTerms[oldNames.slice(3).indexOf("hsCan")].type)===compact("Canonical (orbit 196 (t-25)) s S"));
 ck("final bit is same sa",newTerms.at(-1).type==="sa = 0"&&newNames.at(-1)==="hFirstBitZero");
 ck("new row witness names",same(newNames.slice(234,242),["s1","S1","s2","S2","s3","S3","s4","S4"]));
 ck("no added caller",api.retention.new_caller_premises===0&&api.retention.total_selected_terms===260&&api.retention.total_witnesses===35);
 inv.literal_copies.forEach((c,i)=>{hash("complete canonical donor"+i,c.donor_source,c.donor_identity);const target=i===0?prep:source;ck("literal canonical copy"+i,c.donor_source.slice(c.donor_start,c.donor_start+c.text.length)===c.text&&target.slice(c.target_start,c.target_start+c.text.length)===c.text);});
 ck("selected c8ab canonical provenance",inv.literal_copies[0].donor_identity.computed_git_blob==="c8ab2eafab23493f93be019a4c9ab0b71024927b");
 ck("prepared declarations exact",inv.literal_copies.slice(1).every(c=>c.donor_identity.computed_git_blob==="ac07680bc987cbbb5165680220459566c2c61a4e"));
 hash("unchanged whole parent",inv.unchanged_parent.source,inv.unchanged_parent.identity);
 ck("parent31c3 literal",inv.unchanged_parent.identity.computed_git_blob==="31c3a5d0ac6c22444d3423cbc4feba336018d4fc"&&modules.get(inv.unchanged_parent.module).body===inv.unchanged_parent.source);
 for(let n=1;n<=4;n++){
  const age=25+n,min=22-n,target=n===1?"S":"S"+(n-1),prior=n===1?"s":"s"+(n-1);
  ck("canonical time"+n,source.includes("Canonical (orbit 196 (t-"+age+")) s"+n+" S"+n));
  ck("exact subtraction identity"+n,source.includes("have hTime"+n+" : (t-"+age+")+1 = t-"+(age-1)+" := by omega"));
  ck("same canonical forward join"+n,compact(source).includes(compact("nextColumns (columnSum s"+n+" S"+n+") S"+n+" j = columnSum "+prior+" "+target+" j")));
  ck("derived width"+n,source.includes("have hS"+n+"Large : "+min+" ≤ S"+n+" := by"));
 }
 ck("four canonical predecessor applications",(source.match(/^    canonical_step_pair_predecessor /gm)||[]).length===4);
 ck("one full29 application",(source.match(/\.four_incoming_ten_thirteen_low_fourth_impossible/g)||[]).length===1);
 const application="(columnSum s4 S4) (columnSum s3 S3) (columnSum s2 S2) (columnSum s1 S1) (columnSum s S) S4 S3 S2 S1 S sb hs4Adm hs3Adm hs2Adm hs1Adm hs4Width hs3Width hs2Width hs1Width hs4Join hs3Join hs2Join hs1Join (by omega) hsb hHead0 hSecond hHead2 hFourth";
 ck("exact same-row full29 application",compact(source).includes(compact(application)));
 ck("first bit contradiction derives both scalar targets",source.includes("have hOne : sa = 1 := by omega")&&source.includes("have hSecond : columnSum s S 1 = 13 := by omega")&&source.includes("have hFourth : columnSum s S 3 ≤ 16 := by omega"));
 ck("four full list projections",[0,1,2,3].every(j=>source.includes("congrArg (fun xs : List Nat => xs.getD "+j+" 0) hSCoefficients")));
 hash("external full29 supplier",x.supplier.source.body,x.supplier.source.identity);
 hash("external full29 audit",x.supplier.audit.body,x.supplier.audit.identity);
 ck("literal supplied full29 source",x.supplier.source.identity.computed_git_blob==="6d25960d5dbb6ad6a9c9f6daa54f65a44ccb5029"&&x.supplier.source.body.includes(ty.generic_full29_header+" := by"));
 ck("literal supplied full29 audit",x.supplier.audit.identity.computed_git_blob==="d97ceaeb8acc3699a616d629ba23e822c2d46308"&&x.supplier.audit.body.includes(ty.generic_full29_header.replace(/^theorem\s+\S+/,"example")+" := by"));
 ck("full29 all caller names",same(args(ty.generic_full29_header),["w","v","u","q","t","W","V","U","Q","T","b","hw","hv","hu","hq","hWV","hVU","hUQ","hQT","hwv","hvu","huq","hqt","hT","hb","h0","h1","h2","h3"]));
 const newPins=["8cc6e7dfcddb5c8533a8f54c7543486291f64aed","0764ab529d7f04721c5b10f4c234f387e6c7ee31"],oldPins=["589138f6bfd6b49db5005b1d2b7c91c8bf20bb21","aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade"];
 inv.source_selection_overlays.forEach((r,i)=>{
  hash("overlay historical"+i,r.before,r.before_identity);hash("overlay selected"+i,r.after,r.after_identity);
  ck("exact supplier overlay pins"+i,r.before_identity.computed_git_blob===oldPins[i]&&r.after_identity.computed_git_blob===newPins[i]);
  ck("supplier forward"+i,r.before.slice(r.position,r.position+r.old.length)===r.old&&r.before.slice(0,r.position)+r.new+r.before.slice(r.position+r.old.length)===r.after);
  ck("supplier inverse"+i,r.after.slice(r.position,r.position+r.new.length)===r.new&&r.after.slice(0,r.position)+r.old+r.after.slice(r.position+r.new.length)===r.before);
  ck("single selected source"+i,x.sources.filter(s=>s.module===r.module).length===1&&modules.get(r.module).body===r.after&&!x.sources.some(s=>s.computed_git_blob===oldPins[i]));
  ck("unchanged supplier public headers"+i,same(publicHeaders(r.before),publicHeaders(r.after)));
  ck("unchanged supplier imports"+i,same(imports(r.before),imports(r.after)));
 });
 hash("N3 exact supplier repair record",x.supplier.n3_packet.body,x.supplier.n3_packet.identity);
 const nr=JSON.parse(x.supplier.n3_packet.body);ck("N3 authority matches selected source",x.supplier.n3_packet.identity.computed_git_blob==="df03060626d892f6c859e0225c850b5580f1fc90"&&nr.repaired_source.git_blob===newPins[1]&&nr.full_arguments===9&&nr.compiler_success_claimed===false);
 ck("both explicit closure overlays",cl.source_selection_overlays.length===2&&cl.source_selection_overlays.every((r,i)=>r.selected.computed_git_blob===newPins[i]&&r.historical.computed_git_blob===oldPins[i]));
 ck("historical packets remain unchanged",cl.parent_snapshots_remain_immutable===true&&cl.parent_packet==="02bd41daf7d8b5d4fdd9fc8188e237519273a4f5");
 ck("source-only no runtime or native authority",api.native===null&&api.runtime===null&&api.base_commit===null&&cl.native===null&&cl.runtime_context===null&&cl.base_commit===null&&inv.native===null);
 return {schema:"p196-source35-oldest-growing-first-bit-zero-author-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",check_count:checks.length,failed_count:checks.filter(c=>!c.pass).length,scope:api.scope,retention:api.retention,graph:{nodes:60,edges:91},checks,qualification:"Complete source/interface/canonical construction/retention/DAG/inverse and exact supplier selection only. No Lean/native/provider/ref action or acceptance transfer."};
}

function retainedTerms(expr) {
 function unwrap(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function splitTop(s,mark){let d=0,b=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(d===0&&b===0&&s[i]===mark){out.push(s.slice(start,i));start=i+1;}}out.push(s.slice(start));return out;}
 function binderNames(s){let names=[],i=0;for(;;){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i>=s.length)break;if(s[i]==="("){let start=++i,d=1;for(;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d)break;}names.push(...s.slice(start,i).split(":")[0].trim().split(/\s+/));i++;}else{names.push(...s.slice(i).split(":")[0].trim().split(/\s+/));break;}}return names;}
 function walk(s){s=unwrap(s);if(s.startsWith("∃")){let d=0,p=-1;for(let i=1;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]===","&&d===0){p=i;break;}}if(p<0)throw Error("existential comma");return [...binderNames(s.slice(1,p)).map(name=>({kind:"witness",name})),...walk(s.slice(p+1))];}
 if(s.startsWith("∀"))return [{kind:"fact",type:s}];const parts=splitTop(s,"∧");if(parts.length>1)return [{kind:"fact",type:unwrap(parts[0])},...walk(parts.slice(1).join("∧"))];return [{kind:"fact",type:s}];}
 return walk(expr);
}
