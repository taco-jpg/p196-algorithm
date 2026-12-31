function reviewExact59(g, textPin, equal) {
 const checks=[],chk=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail?{detail}:{})}),eq=(id,a,b)=>chk(id,equal(a,b)),j=s=>JSON.parse(g(s)),np=p=>({git_blob:p.git_blob||p.blob,bytes:p.bytes,sha256:p.sha256});
 const d=j("9128b46b44455f7babf2cd898241dcf38415350e"),before={},after={};
 for(const x of d.before_after){before[x.path]=g(x.before.git_blob);after[x.path]=g(x.after.git_blob);eq("before:"+x.path,textPin(before[x.path]),np(x.before));eq("after:"+x.path,textPin(after[x.path]),np(x.after));if(x.literal_unchanged)eq("unchanged:"+x.path,before[x.path],after[x.path]);}
 let files={...before};
 for(const [i,x]of d.code_frames.entries()){eq("code-forward-span:"+i,files[x.path].slice(x.offset,x.offset+x.before.length),x.before);files[x.path]=files[x.path].slice(0,x.offset)+x.after+files[x.path].slice(x.offset+x.before.length);}
 for(const p of new Set(d.code_frames.map(x=>x.path)))eq("code-forward-whole:"+p,files[p],after[p]);
 for(const [i,x]of [...d.code_frames].reverse().entries()){eq("code-reverse-span:"+i,files[x.path].slice(x.offset,x.offset+x.after.length),x.after);files[x.path]=files[x.path].slice(0,x.offset)+x.before+files[x.path].slice(x.offset+x.after.length);}
 for(const p of new Set(d.code_frames.map(x=>x.path)))eq("code-reverse-whole:"+p,files[p],before[p]);
 const paths=[...new Set(d.json_operations.map(x=>x.file))],data=Object.fromEntries(paths.map(p=>[p,JSON.parse(before[p])]));
 function op(x,rev,i){let p=data[x.file];for(const k of x.path.slice(0,-1))p=p[k];const k=x.path.at(-1),a=rev?"after":"before",b=rev?"before":"after";eq("json-presence:"+rev+":"+i,Object.hasOwn(p,k),x[a+"_present"]);if(x[a+"_present"])eq("json-value:"+rev+":"+i,p[k],x[a]);if(x[b+"_present"])p[k]=JSON.parse(JSON.stringify(x[b]));else delete p[k];}
 d.json_operations.forEach((x,i)=>op(x,false,i));for(const p of paths)eq("json-forward-whole:"+p,JSON.stringify(data[p],null,2)+"\n",after[p]);
 [...d.json_operations].reverse().forEach((x,i)=>op(x,true,i));for(const p of paths)eq("json-reverse-whole:"+p,JSON.stringify(data[p],null,2)+"\n",before[p]);
 eq("delta-counts",[d.code_frames.length,d.json_operations.length,d.before_after.filter(x=>x.literal_unchanged).length],[6,29,9]);
 eq("prior58-bound",j("0e31b7fc73778cbcf54465bf587d8c7ceeaf69c1").candidate_commit,d.parent);
 const contract=JSON.parse(after["STAGE_CONTRACT.json"]),m=JSON.parse(after["PREPARED_INPUT_DATA.json"]),ctx=JSON.parse(after["STANDARD_CONTEXT.json"]),providers=JSON.parse(after["ACCEPTED5.json"]),p106=j("a723b64955871e40fb54d6e64e74e8d7bd8072cd");
 eq("provider-context",providers,ctx.providers);eq("provider-manifest",providers,m.providers);eq("provider5",providers.length,5);
 for(const p of providers){eq("accepted106-subset:"+p.module,p,p106.find(x=>x.module===p.module));eq("provider-source:"+p.module,textPin(g(p.source.git_blob)),np(p.source));eq("provider-imports:"+p.module,g(p.source.git_blob).split(/\r?\n/).filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/)),p.imports);}
 eq("provider-raw-bytes",providers.reduce((a,p)=>a+p.source.bytes+p.object.bytes,0),16326522);eq("provider10-roles",new Set(providers.flatMap(p=>[p.source.git_blob,p.object.git_blob])).size,10);
 eq("subjects-context",m.subjects,ctx.subjects);eq("subjects-contract",m.subjects,contract.subjects);eq("one-source",m.subjects.length,1);
 const t=m.subjects[0],source=g(t.source.git_blob),actualImports=source.split(/\r?\n/).filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
 eq("source-identity",textPin(source),np(t.source));eq("source-actual-imports",actualImports,["Lean","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.PrefixCertificate"]);eq("source-recorded-project-imports",t.imports,actualImports.slice(1));
 eq("source-two-audits",source.split(/\r?\n/).filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),["actual_eighty_nine_tenth_impossible","deadTenWords"]);
 eq("source-limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});eq("same-limits",m.limits,contract.limits);eq("source-peer",j("c8547486e3cb8945c15cada5222bfb78fbc4f27d").source,t.source);eq("source-erratum-unchanged",j("254ae6b42790f7d4c872af44e110faf70bfb15c7").source_changes,[]);
 const controller=g("f087f4393cef18e53f7cde911d95737f3198e46f");
 function body(name){const ls=controller.split("\n"),i=ls.findIndex(x=>x.startsWith("def "+name+"("));let e=i+1;while(e<ls.length&&(!ls[e]||!(/^\S/).test(ls[e])))e++;return ls.slice(i,e).join("\n").replace(/\n+$/,"")+"\n";}
 for(const [name,p]of Object.entries(contract.owner_functions)){eq("eight-core-pin:"+name,textPin(g(p.git_blob)),np(p));eq("eight-core-literal:"+name,body(name),g(p.git_blob));}
 const record=j("8788c09987d8cb90d7924202f9e488fb8f95ffe0"),adoption=j("e5c1d4eccd345d3f4064cb82bf55985b755ef588"),batch=j("4a29995be090e83098227590303b6bd85ae87d71");
 eq("original59-identity",[record.original_run,record.original_job,record.original_head,record.attempt],[52832473395,163545394901,"66f2aefce4885e0bd674a0f2b76a9b18b0fbd947",1]);
 eq("record-adoption-counts",record.counts,adoption.counts);eq("adoption-authorized",[record.adoption_authorized,record.root_adoption_required,adoption.adoption_authorized,adoption.root_adoption_required],[true,false,true,false]);
 eq("exact59-counts",record.counts,{selected:74,pass:16,rejected:9,timeout:0,uninvoked:49,consumed:25,unknown:0,clean_audits:85,accepted_before:1022,accepted_after:1038,consumed_before:683,consumed_after_native:708,consumed_after_global:710,new_object_bytes:21772992});
 const rows=record.dispositions,entered=rows.filter(x=>x.classification==="CONSUMED_COMPLETE"),blocked=rows.filter(x=>x.classification==="EXPLICIT_UNINVOKED");
 eq("all74-ordered",rows.map(x=>x.index),Array.from({length:74},(_,i)=>i));eq("all74-unique",[new Set(rows.map(x=>x.source.git_blob)).size,new Set(rows.map(x=>x.module)).size],[74,74]);eq("25-49-counts",[entered.length,blocked.length],[25,49]);
 for(const r of rows){if(r.classification==="CONSUMED_COMPLETE"){chk("consumed-record:"+r.index,r.invocations===1&&equal(np(r.source),np(r.files["SOURCE.lean.txt"]))&&equal(np(r.receipt),np(r.files["RECEIPT.json"]))&&!!r.files["SOURCE_CONSUMED.json"]);const b=batch.results.find(x=>x.module===r.module);chk("batch-result:"+r.index,!!b&&b.original_invocations===1&&b.accepted_provider_invocations===0&&b.status===r.raw_status&&equal(np(b.source),np(r.source)));if(r.raw_status==="PASS"){eq("original-pass-object:"+r.index,np(b.candidate_object),np(r.object));eq("original-pass-audits:"+r.index,b.printed_axioms,r.ordered_audits);}}else chk("explicit-uninvoked:"+r.index,r.invocations===0&&r.receipt===null&&r.raw_status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&equal(Object.keys(r.files),["UNINVOKED.json"]));}
 eq("blocked-list",batch.uninvoked,blocked.map(x=>x.source.git_blob));eq("blocked-rows",batch.blocked.map(x=>x.source.git_blob),batch.uninvoked);
 const old=j("99173543c6676289db54627fb5d4855080eac5d1"),now=j("d4c7c5e5783e0c3dc1caf54c022c9b1bf4ca773c");
 eq("registry-counts",[old.length,now.length],[1022,1038]);eq("registry-old-prefix",now.slice(0,1022),old);eq("registry16-extension",now.slice(1022),adoption.adoptions.map(x=>x.provider));
 for(const a of adoption.adoptions){const r=rows[a.index],o=record.new_objects.find(x=>x.module===a.module);chk("adopted-primary:"+a.index,r.raw_status==="PASS"&&equal(np(a.source),np(r.source))&&equal(np(a.object),np(r.object))&&equal(np(a.original_receipt),np(r.receipt))&&equal(np(a.source_consumed),np(r.files["SOURCE_CONSUMED.json"])));chk("adopted-streams:"+a.index,equal(np(a.stdout),np(r.files["STDOUT.txt"]))&&equal(a.stderr,r.files["STDERR.txt"])&&equal(np(a.installed_supplier),np(r.files["INSTALLED_SUPPLIER.json"])));eq("adopted-ordered-audits:"+a.index,a.audits,r.ordered_audits);eq("new-object-ordered-audits:"+a.index,o.printed_axioms,a.audits);chk("allowed-axioms:"+a.index,a.audits.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));}
 eq("adoption-bytes",adoption.adoptions.reduce((a,x)=>a+x.object.bytes,0),21772992);eq("adoption-audits",adoption.adoptions.reduce((a,x)=>a+x.audits.length,0),85);
 const verification=j("245d21fc34737f2cde3c74928e2221d728056038"),peer=j("a6412dba466b632ede29ff3a735ca82b039fecfe"),review=j("6f28a6b608753a26eece9c09a07e4d6e1f93c4b8");
 chk("original806checks",verification.checks===806&&verification.details.length===806&&verification.details.every(x=>x.ok===true)&&verification.findings.length===0);
 chk("original9437peer",peer.status==="CLOSED_STATIC_9437_CHECKS_14_TOPICS_ZERO_FINDINGS"&&review.static_check_count===9437&&review.open_findings===0&&equal(review.summary,peer.summary));
 const prior=j("f305eeba11a12297809ff4a1d1b9c3bfadbe8acf"),native=j("a4ef9cbacde7dc93da8c629a4801ca40b8ee56cb"),global=j("9d4cc8ddd800ae90bf05ffdd97ea54669a30c38e"),overlay=j("f3a05a145fdfd73d714b68e75f2445f4bef530f5");
 const extra=["35ab02b75ea18b46ba0f939174518c887eaa3151","ca6c3b8753b26d0509ce14e23103ba21fa4f18c2"];
 eq("native708-exact-order",native.consumed_source_ids,[...prior.consumed_source_ids,...entered.map(x=>x.source.git_blob)]);eq("global710-exact-order",global.consumed_source_ids,[...native.consumed_source_ids,...extra]);eq("historical685-exact-order",overlay.consumed_source_ids,[...prior.consumed_source_ids,...extra]);
 eq("ledger-sizes",[prior.consumed_source_ids.length,native.consumed_source_ids.length,global.consumed_source_ids.length,new Set(global.consumed_source_ids).size],[683,708,710,710]);
 const stock3=j("8b28617b3083b2f08c91d423c1164cb2629f5fd6"),stock4=j("9b7b4edfc63f5e95d8dd9608e4eb85418a78885c");
 chk("stock3-oom-preserved",stock3.status==="REJECTED_MEASURED_OUT_OF_MEMORY"&&stock3.accepted===false&&stock3.object===null&&stock3.source.git_blob===extra[0]);
 chk("stock4-scope-preserved",stock4.status==="PASS_STOCK_SOURCE_AND_AXIOM_SCOPE"&&stock4.accepted_within_stock_scope===true&&stock4.project_registry_promotion===false&&stock4.same_object_replay_or_imported_type_audit===false&&stock4.source.git_blob===extra[1]);
 chk("no-stock-project-promotion",extra.every(s=>!now.some(p=>p.source.git_blob===s)));
 chk("all49-uninvoked-fresh",blocked.every(x=>!global.consumed_source_ids.includes(x.source.git_blob)));
 const parallel=j("10205f16e68f37a9fc338100be106b1ee8e82dd6");
 eq("parallel72",parallel.subjects.length,72);chk("single-source-disjoint",!global.consumed_source_ids.includes(t.source.git_blob)&&!now.some(x=>x.source.git_blob===t.source.git_blob)&&!parallel.subjects.some(x=>x.source.git_blob===t.source.git_blob));
 for(const p of providers){const c=now.find(x=>x.module===p.module);chk("canonical-no-conflict:"+p.module,!c||(equal(c.source,p.source)&&equal(c.imports,p.imports)&&c.object.bytes===p.object.bytes&&c.object.sha256===p.object.sha256));}
 return {checks,check_count:checks.length,failed:checks.filter(x=>!x.ok),actual_imports:actualImports,recorded_imports:t.imports,provider_canonical_membership:providers.map(p=>({module:p.module,present:now.some(x=>x.module===p.module)})),execution:false};
}
