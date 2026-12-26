{
  "schema": "p196.actual196-onset12-exclusion.independent-review-helpers.v1",
  "purpose": "Data and source-text review only; no Lean or restoration invocation.",
  "functions": {
    "review": "function reviewOnsetTwelve(input,pinOf,utf8){\nconst {source,sourcePin,intake,api,rawSources,closure,accepted,baseline,delta,interior,root88}=input;\nconst checks=[];const check=(name,pass,evidence)=>{checks.push({name,pass,evidence});if(!pass)throw Error(name);};\ncheck(\"source.pin\",pinOf(source).blob===sourcePin.blob&&pinOf(source).sha256===sourcePin.sha256&&pinOf(source).bytes===sourcePin.bytes,sourcePin);\ncheck(\"source.lines\",source.split(\"\\n\").length===192,{lines:192});\nconst declarations=[...source.matchAll(/^(private )?theorem (\\w+)/gm)].map(m=>({name:m[2],private:!!m[1],offset:m.index}));\ncheck(\"source.declarations\",declarations.length===4&&declarations.filter(d=>!d.private).length===2,declarations);\ncheck(\"source.prints\",JSON.stringify(source.match(/^#print axioms .+$/gm))===JSON.stringify([\"#print axioms nine_holding_onset_twelve_impossible\",\"#print axioms actual_A0_onset_fourteen\"]),{prints:2});\ncheck(\"source.imports\",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify([\"import P196.Actual196AZeroOnsetTenExclusion\"]),{direct_imports:1});\ncheck(\"source.options_reused\",JSON.stringify(source.match(/^set_option .+$/gm))===JSON.stringify(baseline.match(/^set_option .+$/gm)),source.match(/^set_option .+$/gm));\ncheck(\"source.no_holes\",!/\\b(sorry|admit|axiom|native_decide|unsafe)\\b/.test(source),{strict_pending:true});\nlet forward=delta.before;for(const [i,e]of delta.changes.entries()){check(\"header.forward.unique.\"+i,forward.split(e.before).length===2,{before:e.before,after:e.after});forward=forward.replace(e.before,e.after);}\ncheck(\"header.forward\",forward===delta.after,{baseline:delta.baseline});\nlet reverse=delta.after;for(const [i,e]of [...delta.changes].reverse().entries()){check(\"header.reverse.unique.\"+i,reverse.split(e.after).length===2,{after:e.after});reverse=reverse.replace(e.after,e.before);}\ncheck(\"header.reverse\",reverse===delta.before,{changes:delta.changes.length});\ncheck(\"header.source_binding\",baseline.includes(delta.before+\":= by\")&&source.includes(delta.after+\":= by\"),{new_hypotheses_added:false});\nconst oldStart=baseline.indexOf(\"private theorem word_agrees\"),oldEnd=baseline.indexOf(\"\\n/--\",oldStart),newStart=source.indexOf(\"private theorem word_agrees\"),newEnd=source.indexOf(\"\\n/--\",newStart);\ncheck(\"helper.verbatim\",baseline.slice(oldStart,oldEnd).trim()===source.slice(newStart,newEnd).trim(),{name:\"word_agrees\"});\ncheck(\"APIs.count\",api.bindings.length===21,{bindings:21});\nfor(const b of api.bindings){const s=rawSources[b.source.blob];check(\"API.source.\"+b.name,!!s&&pinOf(s.raw).sha256===b.source.sha256&&pinOf(s.raw).bytes===b.source.bytes,b.source);const rawBytes=utf8(s.raw),bodyBytes=utf8(b.body);const actual=rawBytes.slice(b.byte_offset,b.byte_offset+b.byte_length);check(\"API.bytes.\"+b.name,bodyBytes.length===b.byte_length&&bodyBytes.every((v,i)=>actual[i]===v),{source:b.source,offset:b.byte_offset,length:b.byte_length});check(\"API.sha.\"+b.name,pinOf(b.body).sha256===b.sha256,{sha256:b.sha256});}\ncheck(\"APIs.defining_bodies\",new Set(api.bindings.map(b=>b.source.blob)).size===9,{bodies:9,additional_layout_body:interior.pin});\ncheck(\"CarryIsland.layout\",interior.raw.includes(\"k ≤ i ∧ i + 1 ≤ j ∧ j < N - 1 - i ∧\")&&interior.raw.includes(\"carry q j = 0 ∧ carry q (j + 1) = 1\"),{source:interior.pin});\ncheck(\"quiet.carry_and_preceding_nine\",baseline.includes(\"p (j - 1) = 9 ∧ carry p j = 1 ∧\"),{name:\"nine_holding_quiet_before_rise\"});\ncheck(\"Root88.exact_current\",JSON.stringify(root88).includes(\"a71549ad150ffd4f8399bacab02a7a1a0276c991\")&&JSON.stringify(root88).includes(\"dac02e750d700295eaee2cd6438ef690af4fec00\"),{authority:intake.prerequisite_root88});\ncheck(\"accepted139.count\",Object.keys(accepted.modules).length===139&&closure.accepted.length===139,accepted.counts);\nfor(const n of closure.accepted)check(\"accepted.record.\"+n.module,JSON.stringify(n.metadata)===JSON.stringify(accepted.modules[n.module]),{module:n.module,source_sha256:n.metadata.source_sha256,object_sha256:n.metadata.object_sha256,raw_audit:\"REUSED_ONLY\"});\nconst by=new Map(closure.accepted.map(n=>[n.module,{module:n.module,imports:n.metadata.imports}]));for(const p of closure.pending){check(\"pending.not_accepted.\"+p.module,!by.has(p.module),{source:p.source,status:\"STRICT_PENDING\"});by.set(p.module,p);}\ncheck(\"closure.total\",by.size===146&&closure.pending.length===7,{total:146,accepted:139,pending:7});\nconst seen=new Set(),active=new Set(),edges=[],external=[],order=[];function visit(m){if(m===\"Std\")return;if(seen.has(m))return;if(active.has(m))throw Error(\"cycle\");const n=by.get(m);if(!n)throw Error(\"missing \"+m);active.add(m);for(const d of n.imports){if(d===\"Std\")external.push({from:m,to:d});else edges.push({from:m,to:d});visit(d);}active.delete(m);seen.add(m);order.push(m);}visit(intake.module);\nconst edgeCode=e=>e.from+\" -> \"+e.to,sorted=xs=>xs.map(edgeCode).sort();\ncheck(\"closure.reachable_exact\",seen.size===146,{nodes:seen.size});\ncheck(\"closure.edge_sets\",JSON.stringify(sorted(edges))===JSON.stringify(sorted(closure.project_edges))&&edges.length===239,{project_edges:239});\ncheck(\"closure.external_edges\",JSON.stringify(sorted(external))===JSON.stringify(sorted(closure.external_import_edges))&&external.length===5,{Std_edges:5});\nconst positions=new Map(closure.topological_order.map((m,i)=>[typeof m===\"string\"?m:m.module,i]));for(const e of edges)check(\"topology.\"+edgeCode(e),positions.get(e.to)<positions.get(e.from),e);\ncheck(\"closure.no_TwelveOnset_or_TwelveActual\",![...seen].some(m=>m===\"P196.Actual196AZeroOnsetTwelve\"||m===\"P196.Actual196AZeroOnsetTwelveActual\"),{pending_chain_only:true});\nconst expectedPending=[\"P196.Actual196OverflowPredecessor\",\"P196.Actual196AZeroInterior\",\"P196.Actual196OverflowSkewNine\",\"P196.Actual196AZeroFirstOddNine\",\"P196.Actual196AZeroAlternatingRise\",\"P196.Actual196AZeroOnsetTenExclusion\",\"P196.Actual196AZeroOnsetTwelveExclusion\"];\ncheck(\"closure.pending_set\",JSON.stringify(closure.pending.map(p=>p.module).sort())===JSON.stringify(expectedPending.sort()),{pending:7});\nconst scalar=[];for(let before=0;before<=1;before++)for(let after=0;after<=1;after++){const reflection=before===Math.floor((9+after)/10);scalar.push({before,after,reflection,same:!reflection||before===after,onset5:before===1&&after===Math.floor((5+before)/10),joint:reflection&&before===1&&after===Math.floor((5+before)/10)});}\ncheck(\"scalar.reflection\",scalar.every(s=>s.same),scalar);check(\"scalar.no_joint_onset5\",scalar.every(s=>!s.joint),{domain:4,solutions:0});\ncheck(\"index.identity_domains\",Array.from({length:24},(_,n)=>n+1).every(N=>Array.from({length:N-1},(_,i)=>i+1).every(j=>N-(j-1)===N-j+1&&N-1-(j-1)===N-j&&j-1+1===j&&j+1<=N)),{purpose:\"Bounded arithmetic cross-check only; source omega proves arbitrary valid indices.\"});\nreturn {checks,data_count:checks.length,all_pass:checks.every(c=>c.pass),declarations,scalar,closure:{nodes:146,accepted:139,pending:7,project_edges:239,Std_edges:5},source:sourcePin};\n}"
  },
  "inputs": {
    "intake": {
      "blob": "13983d4dfe7b6dee590cc810065cfa1c0ef7a86e",
      "sha256": "3200a17a0ead3c7d933c87ce4bbb528c0ae06c07effe93e450ab80fe2c6135ad",
      "bytes": 1819
    },
    "source": {
      "blob": "5e76045101dedcab820d557a11b6da4e320ab95f",
      "sha256": "e53555e0b0b73052f1b9230ee3e2e82f2a72a827067c19b50f6a65e0dcddfa35",
      "bytes": 7962
    },
    "APIs": {
      "blob": "02ef2abc853df3d9ee11186ba00487a09a700f58",
      "sha256": "59a798a64e02a0f4a53223458d38aae7edf56d3023c2be2ab29cd0849b372af1",
      "bytes": 24833
    },
    "closure": {
      "blob": "4cb662de0ebfb7ae94393b134b5f23669f038a8e",
      "sha256": "06775f2da8d17d1d782685b073c1f482f91c3212fc9314c10689808831729c46",
      "bytes": 332808
    },
    "accepted139": {
      "blob": "41f486571bc01162ae0bc91e044fa1387282fc97",
      "sha256": "ebbac0d3a4f7542abb37248d28531f1dc67a7edbf0adc148624bc6f4d6507338",
      "bytes": 300724
    },
    "baseline": {
      "blob": "a71549ad150ffd4f8399bacab02a7a1a0276c991",
      "sha256": "fd831929606fd83ced04e1077b0aa5c1a6ea12e20541cec94b7e57a9421bb899",
      "bytes": 20454
    },
    "header_delta": {
      "blob": "4ba4144b066a70768987e9088c9cc04c60f76576",
      "sha256": "53062ae9ddb99a6c296d0e1615a8a5e64d0b124e4f7e5567e6e2f963a3a0f534",
      "bytes": 4309
    },
    "root88": {
      "blob": "7985e3b1c82ec4af456c5aeedaa04787b5d11988",
      "sha256": "bd8ed84d8d5d41d5203447e162ae3b558a0f601d3f928ba2e2381666e9de4b3c",
      "bytes": 7245
    }
  },
  "preexisting_hash_functions": "Exact previously bound c730c21af7cff9de7ddbd667d6105909d6e1e3d0; cryptographic hash evaluation is identity verification only."
}
