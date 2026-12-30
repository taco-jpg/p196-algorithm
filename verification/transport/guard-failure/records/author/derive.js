return function(H,previousRaw,observationRaw){
"use strict";
const S=JSON.parse(previousRaw),R=Object.fromEntries(S.records.map(r=>[r.role,r.complete_utf8])),pairs=[],out={...R};
const need=(v,c)=>{if(!v)throw Error(c);};
function patch(role,work){const before=R[role];let current=before;const spans=[];
const edit=(oldText,newText,label,count=1)=>{need(oldText!==newText,"EMPTY_EDIT:"+label);let actual=0,from=0;
for(;;){const i=current.indexOf(oldText,from);if(i<0)break;spans.push({offset_utf16:i,before:oldText,after:newText,label});current=current.slice(0,i)+newText+current.slice(i+oldText.length);from=i+newText.length;actual++;}
need(actual===count,"EDIT_COUNT:"+role+":"+label+":"+actual);};
work(edit,()=>current);out[role]=current;
let f=before;for(const p of spans){need(f.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before,"FORWARD_SPAN");f=f.slice(0,p.offset_utf16)+p.after+f.slice(p.offset_utf16+p.before.length);}
let z=current;for(const p of spans.slice().reverse()){need(z.slice(p.offset_utf16,p.offset_utf16+p.after.length)===p.after,"INVERSE_SPAN");z=z.slice(0,p.offset_utf16)+p.before+z.slice(p.offset_utf16+p.after.length);}
need(f===current&&z===before,"WHOLE_PAIR");
pairs.push({role,before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(current),complete_utf8:current},coordinate_system:"sequential UTF-16 code-unit offsets in the current preceding image",spans});}
const target={run_id:52724487810,run_attempt:1,job_id:163178228990,head:"fdc10eddf14ad41538fb5c06fd9fc6f72df9dfda",workflow_path:".github/workflows/verify-outercatalog-hosted-diagnostic.yml",artifact_id:18229851454,artifact_name:"hosted-outercatalog-52724487810-1",archive:{bytes:22394040,sha256:"fcaac98a5e4c1252c8780db54a24b8aa05a51941ca6ce321ae62a45a4b37e346"}};
const limits={...JSON.parse(R["selection.json"]).limits,chunks:43,blob_posts:43,requests:47,received_bytes:25165824,sent_bytes:30822400,manifest_bytes:65536,receipt_bytes:65536};
const oldHeader=R["relay.py"].slice(R["relay.py"].indexOf("TARGET = {"),R["relay.py"].indexOf("RUN_URL = "));
const header='TARGET = '+JSON.stringify(target,null,4)+'\nLIMITS = '+JSON.stringify(limits,null,4)+'\n';
patch("relay.py",edit=>edit(oldHeader,header,"exact-current-target-and-finite-43-chunk-caps"));
patch("render.js",edit=>{
edit("52718196624","52724487810","source-run");
edit("18227352186","18229851454","source-artifact");
edit("912735","22394040","source-zip-bytes");
edit("98461840b0c339d1c74f7086de653d4d5bd5b307f42f9706a84f708be20e3d4c",target.archive.sha256,"source-zip-sha256");
edit("Exercise ten owned network-free transfer cases","Exercise eleven owned network-free transfer cases","current-owned-case-count");
});
const focused=String.raw`
    def test_11_current_archive_size_and_complete_43_post_fit(self):
        size = 22394040
        self.assertEqual(M.TARGET["archive"]["bytes"], size)
        self.assertEqual(M.LIMITS["raw_chunk_bytes"], 524288)
        self.assertEqual(M.LIMITS["chunks"], 43)
        raw = (bytes(range(256)) * ((size + 255) // 256))[:size]
        event, env = event_and_env()
        context = M.event_binding(selected(), event, env)

        class MaxHeadersNetwork(Network):
            def open(self, request, timeout):
                response = super().open(request, timeout)
                for key in ("X-RateLimit-Limit", "X-RateLimit-Remaining", "X-RateLimit-Used",
                            "X-RateLimit-Reset", "Retry-After"):
                    response.headers[key] = "9" * 20
                response.headers["X-GitHub-Request-Id"] = "A" * 128
                return response

        with mock.patch.object(M, "TARGET", target_for(raw)):
            network, plans = MaxHeadersNetwork(raw), []
            relay = M.Relay(TOKEN, context, opener=network, clock=lambda: 0,
                            publication_ready=lambda value: plans.append(copy.deepcopy(value)))
            relay.execute()
            self.assertTrue(relay.complete)
            self.assertEqual(relay.archive_identity, M.identity(raw))
            self.assertEqual(len(relay.planned), 43)
            self.assertEqual(relay.planned[-1]["offset"], 42 * 524288)
            self.assertEqual(relay.planned[-1]["raw_identity"]["bytes"], 373944)
            self.assertEqual(relay.counts["requests"], 47)
            self.assertEqual(relay.counts["blob_posts"], 43)
            self.assertEqual(relay.counts["metadata_gets"], 2)
            self.assertEqual(relay.counts["archive_gets"], 1)
            self.assertEqual(relay.counts["signed_delivery_gets"], 1)
            self.assertLessEqual(relay.counts["sent_bytes"], M.LIMITS["sent_bytes"])
            self.assertLessEqual(relay.counts["received_bytes"], M.LIMITS["received_bytes"])
            self.assertLessEqual(len(M.encode(plans[0])), M.LIMITS["manifest_bytes"])
            self.assertLessEqual(len(M.encode(relay.manifest())), M.LIMITS["manifest_bytes"])
            self.assertLessEqual(len(M.encode(relay.receipt())), M.LIMITS["receipt_bytes"])
            self.assertTrue(all(r.closed for r in network.responses))
            self.assertNotIn(TOKEN.encode(), M.encode(relay.manifest()))
            self.assertNotIn(b"sig=", M.encode(relay.receipt()))
            calls = len(network.calls)
            with self.assertRaises(M.Stop):
                relay.once("POST", M.BLOB_URL, "blob_posts", b"{}")
            self.assertEqual(len(network.calls), calls)
        overflow = raw + b"x" * (43 * 524288 + 1 - len(raw))
        with mock.patch.object(M, "TARGET", target_for(overflow)):
            with self.assertRaises(M.Stop):
                list(M.chunks(overflow))
`;
patch("test_relay.py",edit=>{
edit('self.assertEqual(M.LIMITS["requests"], 17)','self.assertEqual(M.LIMITS["requests"], 47)',"current-total-request-cap");
edit('self.assertEqual(M.LIMITS["blob_posts"], 13)','self.assertEqual(M.LIMITS["blob_posts"], 43)',"current-blob-post-cap");
edit("\n\ndef main():",focused+"\n\ndef main():","owned-current-size-and-budget-case");
});
patch("reassemble.js",(edit,get)=>{
edit("<=24576","<=65536","complete-current-manifest-bound");
for(const [a,b,label] of [["52718196624","52724487810","source-run"],["18227352186","18229851454","source-artifact"],["38ee5890f17d6760015f149916e89d5fbe0677e3",target.head,"source-head"],["912735","22394040","source-zip-bytes"],["98461840b0c339d1c74f7086de653d4d5bd5b307f42f9706a84f708be20e3d4c",target.archive.sha256,"source-zip-sha256"]]){
const count=get().split(a).length-1;edit(a,b,label,count);}
edit("M.chunks.length===2","M.chunks.length===43","exact-current-chunk-domain");
edit("C.count===2&&row.index===i&&row.count===2","C.count===43&&row.index===i&&row.count===43","exact-current-chunk-count");
edit("M.publication.length===2","M.publication.length===43","exact-current-publication-domain");
});
const selected=JSON.parse(R["selection.json"]);selected.target=target;selected.limits=limits;
for(const role of ["relay.py","test_relay.py"])selected.programs[role]=H.pin(out[role]);
const selectionRaw=JSON.stringify(selected,null,2)+"\n";
patch("selection.json",edit=>edit(R["selection.json"],selectionRaw,"current-inert-selection"));
const observation=JSON.parse(observationRaw);
need(observation.run===target.run_id&&observation.job===target.job_id&&observation.head===target.head&&observation.artifact.id===target.artifact_id,"ACTUAL_FAILURE_JOIN");
patch("terminal-observation.json",edit=>edit(R["terminal-observation.json"],observationRaw,"current-observed-failure-only"));
const readme="# Recover the current OuterCatalog Guard-stage failure\n\nThis inactive source selects original run 52724487810, attempt 1, job 163178228990, head fdc10eddf14ad41538fb5c06fd9fc6f72df9dfda and artifact 18229851454. The exact 22,394,040-byte ZIP has SHA256 fcaac98a5e4c1252c8780db54a24b8aa05a51941ca6ce321ae62a45a4b37e346. Original LOG 136c45af8cafa91435cc0ef8888721fd7c9c07dc is already retained; it is not acquired by this transfer.\n\nThe original run reports nineteen proof processes and nine replays after successful restoration of 5,145 runtime members. Its last recorded compiler stage is P196.Periodic.PeriodFour.Foundations.Guard. The specific compiler cause and full individual fixture receipts remain inside the artifact. These observations confer no native acceptance.\n\nThe transfer keeps the accepted 524,288-byte raw chunk size, exact whole-archive authentication before any publication, token-free signed delivery, fixed endpoints, one archive request, no retries and no member execution. This archive requires exactly 43 chunks, with a final 373,944-byte raw chunk. The finite caps are 43 Git blob POSTs and 47 total requests, 25,165,824 response bytes, 30,822,400 request bytes, and 65,536 bytes each for complete manifests and receipts. Existing wall 300 seconds, CPU 120 seconds, address space 256 MiB, file size 16 MiB, per-request 20 seconds and individual chunk/request limits remain literal. Budget exhaustion remains a failure.\n\nAll relay function bodies are literal Transfer2. Nine prior Python method bodies remain literal; the tenth changes only its two expected request counters. One added network-free case exercises the complete current-size 43-POST path, maximal allowlisted headers, exact last chunk, manifest/receipt bounds, response closure, privacy and refusal before a 44th POST or chunk. Eleven current Python cases remain unrun. The separate read-only reassembler requires all 43 exact indexed chunks and the exact whole ZIP hash; it never validates or executes archive members.\n\nA genuine current Root source review and exact fresh main-before binding are required before the workflow becomes active. Original Transfer2 source, approvals, failures and all complete before/after spans are retained. This package creates no controller, grant, ref update, artifact acquisition, native invocation or mathematical acceptance.\n";
patch("README.md",edit=>edit(R["README.md"],readme,"current-scope-and-budget-guide"));
const rendered=new Function(out["render.js"])()(H,out["selection.json"],out["relay.py"],out["test_relay.py"]);
patch("workflow.yml",edit=>edit(R["workflow.yml"],rendered.workflow,"deterministic-inert-render"));
need(out["relay.py"].slice(out["relay.py"].indexOf("RUN_URL = "))===R["relay.py"].slice(R["relay.py"].indexOf("RUN_URL = ")),"ALL_RELAY_FUNCTIONS_LITERAL");
return {target,limits,outputs:out,pairs,expected_chunks:43,expected_final_raw_chunk_bytes:373944,renderer_metadata:{fragments:rendered.fragments,max_fragment_chars:rendered.max_fragment_chars,workflow_identity:rendered.workflow_identity},python_cases:null,acquisitions:null,authority:null};
};