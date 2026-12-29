return function(input,H) {
 const checks=[];function ck(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name)}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b)}
 function regions(raw,pattern){const m=[...raw.matchAll(pattern)],out={};for(let i=0;i<m.length;i++)out[m[i][1]]=raw.slice(m[i].index,i+1<m.length?m[i+1].index:raw.length);return out}
 const pairs=input.pairs;
 for(const pair of pairs){let s=pair.before.raw;ck(pair.path+" complete before",eq(H.pin(s),pair.before.identity));for(let i=0;i<pair.spans.length;i++){const e=pair.spans[i];ck(pair.path+" sequential forward "+i,s.slice(e.offset_utf16,e.offset_utf16+e.old.length)===e.old);s=s.slice(0,e.offset_utf16)+e.new+s.slice(e.offset_utf16+e.old.length)}ck(pair.path+" whole after",s===pair.after.raw);ck(pair.path+" complete after",eq(H.pin(s),pair.after.identity));for(let i=pair.spans.length-1;i>=0;i--){const e=pair.spans[i];ck(pair.path+" inverse "+i,s.slice(e.offset_utf16,e.offset_utf16+e.new.length)===e.new);s=s.slice(0,e.offset_utf16)+e.old+s.slice(e.offset_utf16+e.new.length)}ck(pair.path+" whole inverse",s===pair.before.raw)}
 const core=pairs.find(p=>p.path==="account_union.py"),adapter=pairs.find(p=>p.path==="union_map_append_adapter.py"),tests=pairs.find(p=>p.path==="test_union_accounting.py");
 const a=regions(core.before.raw,/^def ([A-Za-z0-9_]+)\(/gm),b=regions(core.after.raw,/^def ([A-Za-z0-9_]+)\(/gm);
 ck("62 retained core declarations",Object.keys(a).length===62);ck("two added declarations",eq(Object.keys(b).filter(k=>!Object.hasOwn(a,k)),["archival_relocation","relocate_archival_owners"]));
 for(const name of Object.keys(a))if(!["compose_inventory","main"].includes(name))ck("core declaration literal "+name,a[name]===b[name]);
 const ar=regions(adapter.before.raw,/^def ([A-Za-z0-9_]+)\(/gm),br=regions(adapter.after.raw,/^def ([A-Za-z0-9_]+)\(/gm);
 for(const name of Object.keys(ar))if(name!=="update")ck("adapter declaration literal "+name,ar[name]===br[name]);
 ck("one helper-only adapter admission",eq(Object.keys(br).filter(k=>!Object.hasOwn(ar,k)),["archival_move_append"]));
 ck("strict adapter SHA join",core.after.raw.includes('ADAPTER_SHA = "'+adapter.after.identity.sha256+'"'));
 const aa=regions(tests.before.raw,/^    def (test_[A-Za-z0-9_]+)\(/gm),bb=regions(tests.after.raw,/^    def (test_[A-Za-z0-9_]+)\(/gm);
 ck("20 exact method names",Object.keys(aa).length===20&&eq(Object.keys(aa),Object.keys(bb)));
 for(const name of Object.keys(aa))if(name!=="test_map_additions_and_edits_append_with_complete_inverse")ck("focused method literal "+name,aa[name]===bb[name]);
 const method="test_map_additions_and_edits_append_with_complete_inverse";
 ck("extended method retains all earlier assertions",bb[method].replace("        archival_rename_cases(self)\n","")===aa[method]);
 const checkpoint=regions(input.checkpoint_tests.raw,/^    def (test_[A-Za-z0-9_]+)\(/gm);
 ck("16 unchanged checkpoint methods",Object.keys(checkpoint).length===16);
 ck("checkpoint complete pin",eq(H.pin(input.checkpoint_tests.raw),input.checkpoint_tests.identity));
 const caps=raw=>raw.split("\n").filter(l=>/^(MAX_[A-Z_]+|RETAIN_SECONDS|RUNTIME_POLICY) =/.test(l));
 ck("all core constant bounds literal",eq(caps(core.before.raw),caps(core.after.raw)));
 ck("existing generator rule literal",a.generator_relocation===b.generator_relocation&&a.relocate_generator_owner===b.relocate_generator_owner);
 ck("original full validation literal",a.validate_map===b.validate_map&&a.update_baseline===b.update_baseline&&a.update_additions===b.update_additions&&a.fixed_rows===b.fixed_rows);
 const rows=JSON.parse(input.owner_rows.raw);ck("owner full pin",eq(H.pin(input.owner_rows.raw),input.owner_rows.identity));
 ck("two complete observed rows",rows.matched_rows.length===2);
 for(const row of rows.matched_rows){ck("observed raw row "+row.collection,eq(H.pin(row.raw_utf8),row.raw_identity));ck("observed encoded row "+row.collection,eq(H.pin(row.worker_encoded_utf8),row.worker_encoded_identity));ck("decoded raw and encoded row "+row.collection,eq(JSON.parse(row.raw_utf8),JSON.parse(row.worker_encoded_utf8)))}
 ck("unchanged canonical reader full pin",eq(H.pin(input.canonical_reader.raw),input.canonical_reader.identity));
 ck("fixture embeds actual canonical reader",tests.after.raw.includes("ARCHIVAL_CANONICAL_READER_SOURCE = "+JSON.stringify(input.canonical_reader.raw)));
 ck("fixture uses actual canonical class",tests.after.raw.includes("migration.PhysicalMigration(candidate, document=decoded)"));
 ck("fixture uses actual streaming adapter",tests.after.raw.includes('result, proof = B.update(raw, {"base_commit": W.BASE,'));
 ck("fixture tests full current source inverse",tests.after.raw.includes('case.assertEqual(b"".join(restored + [result[cursor:]]), raw)'));
 ck("fixture checks false freeze remains rejected",tests.after.raw.includes('case.assertTrue(any("Immutable" in x for x in frozen_reader.validate()))'));
 ck("all actual workflow payloads embedded",input.payloads.every(x=>tests.after.raw.includes(JSON.stringify(x.raw))));
 const c45=JSON.parse(input.C45.raw);ck("C45 whole unchanged",eq(H.pin(input.C45.raw),input.C45.identity));
 const selected=c45.components[0].entries.filter(e=>Object.hasOwn(e,"archival_rename_from"));
 ck("only two reviewed archive entries",selected.length===2);
 for(const row of selected){ck("literal archive before/after "+row.path,eq(row.before,row.after));ck("current core exact payload pin "+row.path,core.after.raw.includes(row.after.git_blob)&&core.after.raw.includes(row.after.sha256));ck("adapter only helper, workflow replaced",row.path.endsWith(".py")?adapter.after.raw.includes(row.path):!adapter.after.raw.includes(row.path))}
 return {schema:"p196.strict-two-archival-owner.static-author-checks.v1",status:"PASS",checks,check_count:checks.length,scope:"Static whole identities, exact forward/inverse and literal/source contracts only. No Python, worker, source-mutating process, native or original endpoint executed.",runtime:null};
};