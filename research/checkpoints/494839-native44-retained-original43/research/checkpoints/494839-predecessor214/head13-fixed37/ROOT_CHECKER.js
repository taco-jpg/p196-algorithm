function reviewHead13Fixed37(D,H){
 const checks=[];const check=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const same=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const pin=(name,s,p)=>check(name,same(H.pin(s),p),{actual:H.pin(s),expected:p});
 const slice=(s,a,b)=>{const bytes=H.utf8(s);return String.fromCharCode(...bytes.slice(a,b));};
 check("fixture is ASCII UTF-8",Array.from(D.fixture.text).every(c=>c.charCodeAt(0)<128));
 check("baseline is ASCII UTF-8",Array.from(D.baseline.text).every(c=>c.charCodeAt(0)<128));
 for(const [n,v] of Object.entries({fixture:D.fixture,baseline:D.baseline,controller:D.controller,restoration:D.restoration,api:D.api,inverse:D.inverse}))pin("whole "+n,v.text,v.pin);
 const I=D.inverse.value,A=D.api.value;
 pin("inverse baseline binding",D.baseline.text,I.baseline);pin("inverse current binding",D.fixture.text,I.current);
 pin("inverse controller binding",D.controller.text,I.controller);pin("inverse restoration binding",D.restoration.text,I.restoration);
 check("eight explicit whole-source edits",I.operations.length===8);
 let current=D.baseline.text;
 for(const o of I.operations){pin("forward before "+o.index,current,o.before_pin);check("forward exact old interval "+o.index,current.slice(o.start_byte,o.start_byte+o.old.length)===o.old);pin("old edit literal "+o.index,o.old,o.old_pin);pin("new edit literal "+o.index,o.new,o.new_pin);current=current.slice(0,o.start_byte)+o.new+current.slice(o.start_byte+o.old.length);pin("forward after "+o.index,current,o.after_pin);}
 check("whole forward equals current fixture",current===D.fixture.text);
 for(const o of [...I.operations].reverse()){pin("reverse before "+o.index,current,o.after_pin);check("reverse exact new interval "+o.index,current.slice(o.start_byte,o.start_byte+o.new.length)===o.new);current=current.slice(0,o.start_byte)+o.old+current.slice(o.start_byte+o.new.length);pin("reverse after "+o.index,current,o.before_pin);}
 check("whole reverse equals baseline fixture",current===D.baseline.text);
 pin("API fixture binding",D.fixture.text,A.fixture);pin("API controller binding",D.controller.text,A.controller);pin("API restoration binding",D.restoration.text,A.restoration);pin("API baseline binding",D.baseline.text,A.baseline_fixture);
 check("45 complete fixture declarations",A.own.length===45&&A.own_count===45);check("39 complete controller declarations",A.called.length===39&&A.called_count===39);
 for(const [kind,rows,s] of [["own",A.own,D.fixture],["called",A.called,D.controller]])for(const r of rows){const n=kind+" "+r.qualified_name;check(n+" source identity",same(r.source_pin,s.pin));check(n+" exact complete interval",slice(s.text,r.start_byte,r.end_byte)===r.full);check(n+" type/body concatenation",r.signature+r.separator+r.body===r.full);pin(n+" complete block",r.full,r.full_pin);pin(n+" full signature",r.signature,r.signature_pin);pin(n+" full body",r.body,r.body_pin);}
 for(const [kind,s]of[["fixture",D.fixture],["controller",D.controller]]){const e=A.module_entrypoints[kind];check(kind+" exact module guard",s.text.slice(e.start_byte)===e.full);pin(kind+" module guard identity",e.full,e.pin);}
 const getCases=s=>{const defs=Array.from(s.matchAll(/^    def ([A-Za-z0-9_]+)\(.*$/gm));const out=new Map();for(let i=0;i<defs.length;i++){const m=defs[i],n=/^test_(\d\d)_/.exec(m[1]);if(!n)continue;const end=i+1<defs.length?defs[i+1].index:s.indexOf("\ndef main():",m.index)+1;out.set(+n[1],{name:m[1],full:s.slice(m.index,end)});}return out;};
 const old=getCases(D.baseline.text),now=getCases(D.fixture.text);
 check("36 old case ordinals retained",old.size===36&&[...old.keys()].every((n,i)=>n===i+1));check("37 current case ordinals exact",now.size===37&&[...now.keys()].every((n,i)=>n===i+1));
 const adapted=new Set([10,21,32,35,36]);let unchanged=0;
 for(const [n,r]of old){check("prior case exists "+n,now.has(n));if(!adapted.has(n)){const eq=r.full===now.get(n).full;check("prior whole case unchanged "+n,eq);if(eq)unchanged++;}}
 check("31 whole prior cases byte exact",unchanged===31);
 const f=D.fixture.text,c10=now.get(10).full,c21=now.get(21).full,c32=now.get(32).full,c36=now.get(36).full,c37=now.get(37).full;
 check("fixed37 count constant",f.includes("EXPECTED_TESTS = 37\n")&&!f.includes("EXPECTED_TESTS = 36"));
 const main=A.own.find(r=>r.qualified_name==="main").full;
 for(const t of ["suite.countTestCases() != EXPECTED_TESTS","result.wasSuccessful() and result.testsRun == EXPECTED_TESTS and not result.skipped","C.atomic_json(Path(args.report), value)",'"network_requests": 0, "Lean_invocations": 0'])check("fixed harness "+t,main.includes(t));
 check("no skipped cases in source",!/@unittest\.skip|skipTest\(|expectedFailure/.test(f));
 for(const t of ['len(C.validate_scope(manifest)), 57','len(manifest["subjects"]), 2','len(manifest["foundation_bundle"]["selected"]), 50','len(manifest["original_objects"]), 7','sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 6'])check("case10 "+t,c10.includes(t));
 check("case32 shared59 root",c32.includes('len(receipt["links"]), 59')&&c32.includes('receipt["original_imports"], 57')&&c32.includes('receipt["new_subject_destinations"], 2'));
 const manifest=D.restoration.value;check("actual restoration scope",manifest.subjects.length===2&&manifest.original_objects.length===7&&manifest.foundation_bundle.selected.length===50);
 const prints=manifest.subjects.flatMap(s=>s.axiom_commands);check("actual six prints",prints.length===6);
 for(const p of prints)check("case21 exact print "+p,c21.includes('"'+p+'"'));
 const tuples=s=>{const m=new Map();for(const x of s.matchAll(/^            ([A-Za-z_]\w*) = \(([\s\S]*?)\)\n/gm)){if(/^[\s,"A-Za-z0-9_]*$/.test(x[2]))m.set(x[1],Array.from(x[2].matchAll(/"([^"]+)"/g),z=>z[1]));}return m;};
 const oldTuples=tuples(old.get(36).full),currentTuples=tuples(c36);
 for(const [name,values]of oldTuples)check("all prior case36 variants "+name,JSON.stringify(values)===JSON.stringify(currentTuples.get(name)),{count:values.length});
 check("17 new projection negatives",currentTuples.get("projection_changes")?.length===17);
 const variants=tuples(c37).get("variants");check("74 official Forward semantic variants",variants?.length===74&&new Set(variants).size===74);
 for(const name of currentTuples.get("projection_changes")||[])check("projection negative has dispatch "+name,c36.indexOf('"'+name+'"',c36.indexOf("for change in projection_changes:"))>=0||name==="official_raw");
 for(const name of variants||[])check("Forward negative has dispatch "+name,c37.indexOf('"'+name+'"',c37.indexOf("for name in variants:"))>=0||(name==="publication_status"&&variants[variants.length-1]==="publication_status"&&c37.includes('else:\n                    bp["status"] = "UNPUBLISHED"')));
 for(const t of ['C.authenticate_head13_native33_originals(bm, ba, md)','self.assertRaises(RuntimeError)','len(current_rows), 57','len(selected_prior), 55','len(old_rows), 153','"current_manifest_unchanged": True','"projection_for_authentication_only": True'])check("case36 projection assertion "+t,c36.includes(t));
 for(const t of ['C.authenticate_forward_official_originals(current_manifest, gate, output)','self.assertEqual(receipt, expected)','"REQUIRED_BEFORE_INSTALL"','semantic_only=True','"raw-pin-corruption"','"subject-overlap"','self.assertEqual((manifest, docs), before)','self.assertEqual(raw_docs, original_bytes)','self.assertEqual(len(pins), 8)','self.assertEqual(len(C.FORWARD_OFFICIAL_METADATA_BINDINGS), 5)','self.assertEqual(len(variants), 74)'])check("case37 actual helper assertion "+t,c37.includes(t));
 for(const helper of ["git_blob","api_json","bounded_gzip","decode_object","copy_original","read_foundation_tar","run_process","download_toolchain"])check("case37 denies "+helper,c37.includes('"'+helper+'"'));
 check("case37 denies external network and processes",c37.includes('C.urllib.request, "urlopen"')&&c37.includes('C.subprocess, "Popen"'));
 check("all source invocations remain zero",["fixture_invocations","ast_invocations","native_invocations"].every(k=>A[k]===0&&I[k]===0));
 return {schema:"p196-root-head13-fixed37-independent-source-review-v1",status:checks.every(x=>x.pass)?"CLOSED_SOURCE_REVIEW_NATIVE_AND_FIXTURE_EXECUTION_PENDING":"SOURCE_COMPARISON_FAILED",fixture:D.fixture.pin,controller:D.controller.pin,restoration:D.restoration.pin,baseline:D.baseline.pin,complete_api:D.api.pin,inverse:D.inverse.pin,counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,fixture_invocations:0,ast_invocations:0,controller_invocations:0,native_invocations:0,scope:"Static whole-source inverse, complete declaration/type/body identity, old-case preservation, concrete historical projection and official Forward fixture source. Does not claim Python or Lean execution."};
}
