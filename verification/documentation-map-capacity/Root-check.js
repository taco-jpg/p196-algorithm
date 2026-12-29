return function review(input) {
 const checks=[]; const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const pin=(body)=>{const b=H.utf8(body),h=S.createBlobHasher(b.length);for(let i=0;i<b.length;i+=100000)h.updateBytes(b.slice(i,i+100000));return h.digest();};
 const same=(a,b)=>["bytes","git_blob","sha256"].every(k=>a[k]===b[k]);
 const bytesEqual=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const cat=parts=>{const out=new Uint8Array(parts.reduce((n,x)=>n+x.length,0));let at=0;for(const x of parts){out.set(x,at);at+=x.length;}return out;};
 const apply=(body,spans)=>{const bytes=H.utf8(body),parts=[];let at=0;for(const s of [...spans].sort((a,b)=>a.start-b.start)){check("span range",Number.isInteger(s.start)&&Number.isInteger(s.end)&&s.start>=at&&s.end>=s.start&&s.end<=bytes.length);check("span exact preimage",bytesEqual(bytes.slice(s.start,s.end),H.utf8(s.old)));parts.push(bytes.slice(at,s.start),H.utf8(s.new));at=s.end;}parts.push(bytes.slice(at));return cat(parts);};
 const records={};for(const r of input.source.records){check("whole record "+r.path,same(pin(r.complete_utf8),r.identity));check("unique record "+r.path,!records[r.path]);records[r.path]=r;}
 check("19 complete records",Object.keys(records).length===19);
 check("no unresolved external source bodies",input.source.complete_required_external_bodies.length===0);
 const pairs=input.correspondence.pairs;check("two whole source pairs",pairs.length===2);
 for(const p of pairs){check("whole before "+p.path,same(pin(p.before.complete_utf8),p.before));check("whole after "+p.path,same(pin(p.after.complete_utf8),p.after));check("whole forward "+p.path,bytesEqual(apply(p.before.complete_utf8,p.forward),H.utf8(p.after.complete_utf8)));check("whole inverse "+p.path,bytesEqual(apply(p.after.complete_utf8,p.inverse),H.utf8(p.before.complete_utf8)));check("after record join "+p.path,records["after/"+p.path].complete_utf8===p.after.complete_utf8);const q=input.preimages.find(x=>x.path===p.path);check("current exact preimage "+p.path,q&&same(q.before,p.before)&&q.mode==="100644"&&q.whole_literal_readback===true);}
 const production=pairs.find(x=>x.path==="tools/audit_checkpoints.py"),test=pairs.find(x=>x.path==="tools/test_documentation_migrated_provenance.py");
 check("sole production change",production.forward.length===1&&production.forward[0].old==="    MAX_MIGRATION_BYTES = 128 * 1024 ** 2\n"&&production.forward[0].new==="    MAX_MIGRATION_BYTES = 160 * 1024 ** 2\n");
 check("existing worker cap",input.manifest.current_worker.map_bytes===167772160&&input.manifest.current_worker.core.git_blob==="75e4fc00e1587e7f717054dc9b149909357fe54e");
 check("same current worker",same(input.manifest.current_worker.core,records["reference/current-final-worker.py"].identity));
 check("measured map exact",input.manifest.measured_map.bytes===143283167&&input.manifest.measured_map.git_blob==="ed7c65f0e3986e6a8d48f96845719109f91b27f0"&&same(input.manifest.measured_map.owner_manifest,records["reference/actual-771-owner-manifest.json"].identity));
 check("old bound too small",143283167>128*1024**2);check("new existing bound adequate for observed map",143283167<160*1024**2);
 function methods(s){const re=/^    def (test_\w+)\(self\):/gm,m=[...s.matchAll(re)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.indexOf("\nif __name__",x.index)>0?s.indexOf("\nif __name__",x.index):s.length)]));}
 const before=methods(test.before.complete_utf8),after=methods(test.after.complete_utf8),name="test_map_change_after_validation_fails_closed";
 check("same47 test names",Object.keys(before).length===47&&JSON.stringify(Object.keys(before))===JSON.stringify(Object.keys(after)));
 for(const n of Object.keys(before))if(n!==name)check("literal old test "+n,before[n]===after[n]);
 check("all old extended-method assertions retained",after[name].endsWith(before[name].split("\n").slice(1).join("\n")));
 check("only test insertion and mock import",test.forward.length===2&&test.forward[0].old==="import unittest\n"&&test.forward[0].new==="import unittest\nfrom unittest import mock\n"&&test.forward[1].old==="");
 for(const fragment of ["143283167","160 * 1024 ** 2 + 1","path.open.assert_not_called()","handle.read.assert_called_once_with(160 * 1024 ** 2 + 1)","self.assertEqual(observed, [160 * 1024 ** 2])"])check("boundary fixture "+fragment,after[name].includes(fragment));
 check("same final test and tool counts",input.finalCounts.tests===968&&input.finalCounts.tools===92&&input.finalCounts.gates===11);
 const native=records["reference/current-native-consumer.py"];check("current native consumer",same(native.identity,input.manifest.native_projection.consumer));
 check("native rule unchanged",native.complete_utf8.includes('if path.startswith("lean/") and ".lake" not in Path(path).parts')&&native.complete_utf8.includes('native_names = set(base_inputs) | set(FULL_IDENTITY_SUPPORT) | {".gitattributes"}'));
 for(const p of pairs)check("outside mathematical/native projection "+p.path,!p.path.startsWith("lean/")&&![".gitattributes","tools/verify.py","tools/lean_source.py","tools/registry_fragments.py"].includes(p.path));
 check("sidecar preserved",input.manifest.unchanged_sidecar.git_blob==="29390c9e84b789cb6ce656114c1fd2c154aa610c"&&input.source.preservation.sidecar_rewritten===false);
 return {schema:"p196.documentation-map-reader-capacity.Root-checks.v1",checks,passed:checks.length,failed:0,Python:null,actual_final_map_fit:null,native:null,qualification:"Complete source and current preimage verification only. No runtime execution or whole source tree equivalence."};
};