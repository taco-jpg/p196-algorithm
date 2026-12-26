{
  "schema": "p196.actual196-a0-tenclock-shared-selector.author-helpers.v1",
  "purpose": "Pure text, API and import-metadata checking only. Does not invoke Lean, native tools, project helpers or accepted binary restoration.",
  "builder_function": "function buildTenSelectorPackage(ctx,pinOf,extractDecl){\n const checks=[];const check=(name,pass,details)=>{checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});if(!pass)throw Error(name);};\n const clean=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes});\n const same=(a,b)=>[\"blob\",\"sha256\",\"bytes\"].every(k=>a[k]===b[k]);\n for(const [name,x]of Object.entries(ctx.texts))check(\"exact_text_\"+name,same(pinOf(x.raw),x.pin),clean(x.pin));\n const old=ctx.texts.original.raw,mid=ctx.texts.aliases.raw,cur=ctx.texts.current.raw;\n const d1=JSON.parse(ctx.texts.alias_delta.raw),d2=JSON.parse(ctx.texts.selector_delta.raw);\n check(\"aliases_forward\",old.slice(0,d1.original_character_offset)+d1.insertion+old.slice(d1.original_character_offset)===mid);\n check(\"aliases_reverse\",mid.slice(0,d1.original_character_offset)+mid.slice(d1.original_character_offset+d1.insertion.length)===old);\n check(\"selector_forward\",mid.slice(0,d2.original_character_offset)+d2.insertion+mid.slice(d2.original_character_offset)===cur);\n check(\"selector_reverse\",cur.slice(0,d2.original_character_offset)+cur.slice(d2.original_character_offset+d2.insertion.length)===mid);\n check(\"two_additions_only\",ctx.texts.current.pin.bytes-ctx.texts.original.pin.bytes===1346+2086);\n const imports=r=>r.split(\"\\n\").filter(x=>/^import /.test(x)),opts=r=>r.split(\"\\n\").filter(x=>/^set_option /.test(x)),prints=r=>r.split(\"\\n\").filter(x=>/^#print axioms /.test(x));\n for(const [name,f]of[[\"imports\",imports],[\"options\",opts],[\"printed_endpoints\",prints]])check(\"unchanged_\"+name,JSON.stringify(f(old))===JSON.stringify(f(cur)),f(cur));\n const declarations=[...old.matchAll(/^(?:(?:private|protected|noncomputable) )?(theorem|def|abbrev|structure)\\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>({kind:m[1],name:m[2],offset:m.index}));\n for(const q of declarations){const d=extractDecl(old,q.name,q.offset);check(\"old_declaration_preserved_\"+q.name,cur.includes(d.text),{kind:q.kind,source_character_offset:q.offset,pin:clean(pinOf(d.text))});}\n const aliases=ctx.alias_records;\n for(const a of aliases){\n  const original=extractDecl(old,a.old).text;\n  const header=original.slice(0,original.indexOf(\":=\")).trimEnd();\n  const expected=header.replace(/^private theorem \\S+/,\"theorem \"+a.name)+\" :=\\n  \"+a.old+\" \"+a.args;\n  check(\"alias_exact_forwarding_\"+a.name,extractDecl(cur,a.name).text===expected,{private_name:a.old,arguments:a.args});\n }\n const copied=old.slice(d2.copied_original_proof_span.start,d2.copied_original_proof_span.end);\n check(\"copied_prefix_old_exact\",copied===ctx.copied_span);\n const updated=copied.replace(d2.sole_copied_span_change.before,d2.sole_copied_span_change.after);\n check(\"copied_prefix_single_change\",copied.split(d2.sole_copied_span_change.before).length===2);\n check(\"selector_exact_reused_proof_prefix\",d2.insertion.includes(updated));\n check(\"selector_width8_explicit\",d2.insertion.includes(\"(hL : 8 ≤ L)\")&&d2.insertion.includes(\"hjoined hL hhead\"));\n check(\"selector_same_nine_witnesses\",d2.insertion.includes(\"d e1 e2 e3 e4 e5 e6 e7 e8 e9\")&&d2.insertion.includes(\"hjoined.2\"));\n check(\"selector_genuine_previous_API\",d2.insertion.includes(\"ZeroGapASecondActual.previous_columns (t-6-3) (L-2) e9 (by omega) he9\"));\n check(\"selector_preserved_canonical_clock\",d2.insertion.includes(\"Canonical (orbit 196 (t-10)) e10 (L-3)\")&&d2.insertion.includes(\"have htime : t-6-3-1 = t-10 := by omega\"));\n check(\"selector_no_first_hit_or_nine_run_assumption\",!/\\b(?:hnines|htail|hwide|firstHit|FirstHit)\\b/.test(d2.insertion));\n const bodyMap={...ctx.bodies,[ctx.texts.original.pin.blob]:old,[ctx.texts.current.pin.blob]:cur,[ctx.texts.current_six.pin.blob]:ctx.texts.current_six.raw};\n const oldAPI=JSON.parse(ctx.texts.old_api.raw),entries=[];\n for(const e of oldAPI.entries){\n  const raw=bodyMap[e.source.blob];check(\"old_api_exact_\"+e.name,typeof raw===\"string\"&&raw.slice(e.start_character,e.end_character)===e.excerpt&&same(pinOf(e.excerpt),e.excerpt_pin));\n  let source=e.source,start=e.start_character,end=e.end_character;\n  if(e.source.blob===ctx.old_six_blob){\n   const r=ctx.texts.current_six.raw;start=r.indexOf(e.excerpt);\n   check(\"current_six_exact_API_\"+e.name,start>=0&&r.indexOf(e.excerpt,start+1)<0);\n   end=start+e.excerpt.length;source=clean(ctx.texts.current_six.pin);\n  }\n  const r=bodyMap[source.blob];\n  entries.push({...e,source,start_character:start,end_character:end,start_byte:pinOf(r.slice(0,start)).bytes,end_byte:pinOf(r.slice(0,end)).bytes});\n }\n const extra=[...aliases.map(a=>({name:a.old,blob:ctx.texts.original.pin.blob,scope:\"UNCHANGED_PRIVATE_PROOF_FORWARDED\"})),{name:\"TenRows\",blob:ctx.texts.original.pin.blob,scope:\"UNCHANGED_SHARED_PHYSICAL_CONTRACT\"},...aliases.map(a=>({name:a.name,blob:ctx.texts.current.pin.blob,scope:\"NEW_PUBLIC_EXACT_FORWARDING_ALIAS\"})),{name:\"joined_tag_zero_ten_rows\",blob:ctx.texts.current.pin.blob,scope:\"NEW_SHARED_GENUINE_TENTH_SELECTOR\"}];\n for(const e of extra){\n  const r=bodyMap[e.blob],d=extractDecl(r,e.name);\n  entries.push({name:\"Actual196AZeroTenClockGapBound.\"+e.name,source:clean(pinOf(r)),start_character:d.start,end_character:d.end,start_byte:pinOf(r.slice(0,d.start)).bytes,end_byte:pinOf(r.slice(0,d.end)).bytes,excerpt_pin:clean(pinOf(d.text)),excerpt:d.text,scope:e.scope});\n  check(\"new_API_bound_\"+e.name,r.slice(d.start,d.end)===d.text);\n }\n const fullBodies=[...new Map(entries.map(e=>[e.source.blob,e.source])).values()];\n for(const p of fullBodies)check(\"full_defining_body_\"+p.blob,same(pinOf(bodyMap[p.blob]),p),p);\n const api={schema:\"p196.actual196-a0-tenclock-shared-selector.exact-APIs.v1\",source:clean(ctx.texts.current.pin),entries,full_source_bodies:fullBodies,original_full_authority:ctx.texts.old_api.pin,dependency_status:\"All 137 historical accepted closure nodes remain inherited. Five current mathematical modules, including this successor, remain strict pending. Original source reviews are reused through exact additive/proof-body deltas.\"};\n const base=JSON.parse(ctx.texts.old_closure.raw),closure=JSON.parse(JSON.stringify(base));\n const replacements=[];\n for(const [module,source,review,qualification]of[\n  [\"P196.Actual196AZeroTenClockGapBound\",ctx.texts.current.pin,null,\"Six additive public theorems only; all original bytes retained. Current independent source review pending.\"],\n  [\"P196.Actual196AZeroEarlierClock\",ctx.texts.current_earlier.pin,ctx.texts.root71.pin,\"Root71 exact three proof-body repairs; original headers and APIs unchanged; strict pending.\"],\n  [\"P196.Actual196AZeroSixClockGapBound\",ctx.texts.current_six.pin,ctx.texts.root176.pin,\"Root176 sole comment-only raw-guard repair on Cap113 corrected source; every declaration unchanged; strict pending.\"]]){\n  const n=closure.nodes.find(n=>n.module===module);check(\"closure_unique_\"+module,closure.nodes.filter(n=>n.module===module).length===1);\n  const prior=JSON.parse(JSON.stringify(n));\n  n.historical_source=n.source;n.source=clean(source);n.status=\"CURRENT_SOURCE_REVIEWED_OR_ADDITIVE_REVIEW_PENDING_STRICT_PENDING\";n.current_qualification=qualification;if(review)n.current_review=clean(review);\n  replacements.push({module,before:prior,after:JSON.parse(JSON.stringify(n))});\n }\n check(\"closure_node_order_unchanged\",closure.nodes.map(n=>n.module).join(\"\\n\")===base.nodes.map(n=>n.module).join(\"\\n\"));\n check(\"closure_topology_unchanged\",JSON.stringify(closure.edges)===JSON.stringify(base.edges)&&JSON.stringify(closure.order)===JSON.stringify(base.order));\n check(\"closure_exact_three_replacements\",replacements.length===3&&closure.nodes.filter((n,i)=>JSON.stringify(n)!==JSON.stringify(base.nodes[i])).length===3);\n check(\"closure_142_137_5\",closure.nodes.length===142&&closure.total===142&&closure.accepted_count===137&&closure.pending_count===5);\n for(let i=0;i<base.nodes.length;i++)if(!replacements.some(r=>r.module===base.nodes[i].module))check(\"unchanged_closure_record_\"+base.nodes[i].module,JSON.stringify(base.nodes[i])===JSON.stringify(closure.nodes[i]));\n const names=new Set(closure.nodes.map(n=>n.module));\n check(\"project_edge_closure\",closure.edges.every(([a,b])=>names.has(a)&&(names.has(b)||b===\"Std\")));\n const pos=Object.fromEntries(closure.order.map((n,i)=>[typeof n===\"string\"?n:n.module,i]));\n check(\"project_edge_order\",closure.edges.every(([a,b])=>b===\"Std\"||pos[b]<pos[a]));\n const reverse=JSON.parse(JSON.stringify(closure));for(const r of replacements)reverse.nodes[reverse.nodes.findIndex(n=>n.module===r.module)]=r.before;\n check(\"closure_full_reverse_exact\",JSON.stringify(reverse)===JSON.stringify(base));\n closure.previous_closure=ctx.texts.old_closure.pin;\n closure.current_binding={source:clean(ctx.texts.current.pin),alias_delta:ctx.texts.alias_delta.pin,selector_delta:ctx.texts.selector_delta.pin,original_Ten1084:ctx.texts.ten1084.pin,Tagged1926:ctx.texts.tagged1926.pin,EarlierClock71:ctx.texts.root71.pin,SixClock176:ctx.texts.root176.pin,History04_runtime_separate:true};\n closure.authority_note=\"Exact inherited 142-node/239-edge closure and 137 accepted records. Only current EarlierClock, comment-corrected SixClock, and additive TenClock source records change. No accepted source/object rebuild or promotion.\";\n const closureDelta={schema:\"p196.actual196-a0-tenclock-shared-selector.closure-delta.v1\",baseline:ctx.texts.old_closure.pin,replacements,unchanged_nodes:139,unchanged_edges:closure.edges.length,forward_reverse_exact:true,metadata_changes:[\"previous_closure\",\"current_binding\",\"authority_note\"].map(field=>({field,before_present:Object.prototype.hasOwnProperty.call(base,field),before:base[field]??null,after:closure[field]}))};\n const manual=[\n {name:\"five_forwarders\",disposition:\"Each theorem has the exact private theorem header, changing only its exported name, and supplies every binder in the same order.\"},\n {name:\"same_actual_history\",disposition:\"The selector retains JoinedNine and its exact e9 witness; previous_columns is applied to the actual orbit time t-9, selecting the genuine e10 at t-10.\"},\n {name:\"same_folded_columns\",disposition:\"The original proof prefix is copied exactly apart from supplying the explicit width hypothesis. Its hcols equality and the existing nine rows are the fields of the returned TenRows.\"},\n {name:\"width_and_clock\",disposition:\"nextWidth and overflowing carry1 force K=L-3. Natural subtraction at t>=10 identifies t-6-3-1 with t-10.\"},\n {name:\"width_floor\",disposition:\"The exact imported joined_rows requires 8<=L. The new public theorem retains that requirement; no unsupported width6 contract is claimed.\"},\n {name:\"no_new_exclusion\",disposition:\"This is a shared selector/API exposure. All original finite certificates and three printed endpoints are unchanged; no new gap bound is asserted here.\"},\n {name:\"strict_status\",disposition:\"The source is authored and data-audited without Lean invocation. Original mathematical reviews are reused; current independent review and strict compilation remain required.\"}\n ];\n return{checks,api,closure,closureDelta,audit:{schema:\"p196.actual196-a0-tenclock-shared-selector.author-audit.v1\",source:clean(ctx.texts.current.pin),status:\"AUTHOR_SOURCE_DATA_CHECKS_PASS_INDEPENDENT_REVIEW_PENDING_STRICT_PENDING\",data_checks:checks.length,manual_dispositions:manual.length,checks,manual_dispositions_detail:manual,all_pass:checks.every(c=>c.pass),counts:{original_declarations:declarations.length,new_public_theorems:6,original_prints:prints(old).length,API_entries:entries.length,defining_bodies:fullBodies.length,closure_nodes:142,accepted_nodes:137,pending_nodes:5},execution:{Lean:0,native:0,accepted_binary_decode:0,proof_rebuild:0}}};\n}",
  "extract_declaration_function": "function extractDecl(raw,name,expectedStart){const safe=name.replace(/[.*+?^${}()|[\\]\\\\]/g,\"\\\\$&\");const re=new RegExp(\"^(?:(?:private|protected|noncomputable) )?(?:theorem|def|abbrev|structure) \"+safe+\"\\\\b\",\"gm\");const matches=[...raw.matchAll(re)].filter(m=>expectedStart===undefined||m.index===expectedStart);if(matches.length!==1)throw Error(\"Declaration ambiguous \"+name+\" \"+matches.length);const start=matches[0].index;const next=/^(?:(?:private|protected|noncomputable) )?(?:theorem|def|abbrev|structure|inductive)\\b|^(?:namespace|end|#print|set_option)\\b/gm;next.lastIndex=start+matches[0][0].length;const m=next.exec(raw);let end=m?m.index:raw.length;const comment=raw.lastIndexOf(\"\\n/--\",end);if(comment>start&&raw.slice(comment,end).includes(\"-/\"))end=comment+1;while(end>start&&/\\s/.test(raw[end-1]))end--;return {start,end,text:raw.slice(start,end)};}",
  "hash_authority": "Git SHA1 and SHA256 via the already retained immutable encoder; helpers receive pinOf(raw) as an explicit dependency.",
  "input_texts": {
    "original": {
      "blob": "03c042ec9561f78b7723307ddc27fc807fbc695f",
      "sha256": "6231e432611366cef5594ef73c1108374586c1bee1ad293a99bfd70340f28b0d",
      "bytes": 24807
    },
    "aliases": {
      "blob": "281eac065ceefe769e5dc4fc87dde42fffe61ef6",
      "sha256": "3e8f522432db8d71f3014293b3271b38f0de887ac3d0834196750db6c296ce36",
      "bytes": 26153
    },
    "current": {
      "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
      "sha256": "48b660da0fa1e1ce6499a5f9a22cb6429d4a380f9228e85276f33fa335647ad5",
      "bytes": 28239
    },
    "alias_delta": {
      "blob": "7292ceee67b83b21edb9568255429c498f01a7c4",
      "sha256": "2915206a26d4cccbf3966906a98e16dc5a6e76daa6406802880b034e3d8d5db7",
      "bytes": 4269
    },
    "selector_delta": {
      "blob": "c0ddcf00fe4b119400d9f11a4e98b5c57e06aa9d",
      "sha256": "e639c99e8316269f19389f523b65459119317010ad1c6ba020e78f771667827e",
      "bytes": 3731
    },
    "old_api": {
      "blob": "748a925c82460adfa5101b417ffb4b791510aff6",
      "sha256": "55c05a69fe643747c0d842f18355f76caa54a50f8e345149f6936ffbd0bb74e6",
      "bytes": 50591
    },
    "old_closure": {
      "blob": "7ef0c76e81a9369d83f95af18e847a0d97ca3aac",
      "sha256": "22adbdb7b2bffe34efd194fe3ef3882e96c5823918d7c878cde8c4c9e07eacb6",
      "bytes": 96621
    },
    "current_six": {
      "blob": "1d45a5238c7ba3237eb0077967f964efa7058f69",
      "sha256": "3623b348ed4e8a10e696aef76c3cdcd04c326f49614389903c68f67694ed229a",
      "bytes": 26283
    },
    "current_earlier": {
      "blob": "25d5d5e79611d8c976c4ed6429c1de966c419e00",
      "sha256": "caa2ea87484531df722221af59812923f635f0a7cb82fc82110015df5c84e5ea",
      "bytes": 20849
    },
    "root71": {
      "blob": "4e5f37bfe7d52c2ffe86e0414b27b6b941d6f690",
      "sha256": "2e0b71689e8ec178ce90df9716b970d2b9890518d40f5f5048369b30a9967525",
      "bytes": 2573
    },
    "root176": {
      "blob": "1525ddda93a36bb5836ffa056de504ddafad9087",
      "sha256": "88e5655b503677bcfb9612571e4c6d0dc88eba08703e8fd9d43609dacdb39d2c",
      "bytes": 2064
    },
    "ten1084": {
      "blob": "1ee47e50d216748ad13fdec0593dada642c50828",
      "sha256": "0ea2c848ed20ff9bb36a51498b7a1bf69327910dde065472c9d828baa30101a9",
      "bytes": 14278
    },
    "tagged1926": {
      "blob": "b9176887254dd67058d81cb47450589505914533",
      "sha256": "00ba336610e30c32053834bab3b1f5abed90991c9d3c2ea480f966ef4c56e7c5",
      "bytes": 12829
    },
    "alias_root17": {
      "blob": "3a1ca9898544867eaf4e8580e0e967d3fc374bef",
      "sha256": "535b0d0f964f8561d321472a516c5cabfb6c8dd1d59d0c6c94c232e1ce3ed988",
      "bytes": 2879
    }
  },
  "original_api_bodies": [
    {
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
      "bytes": 218799
    },
    {
      "blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
      "sha256": "12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",
      "bytes": 12661
    },
    {
      "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
      "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
      "bytes": 6941
    },
    {
      "blob": "214ad919e544f1f0c7b1ceaf873cc497da4e50b9",
      "sha256": "0123f64845508b2afa25a575c875139641129b4671a783cfb6fee14ebac8bae7",
      "bytes": 4677
    },
    {
      "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
      "sha256": "69064f89170502a0e8a856fbeceab4c0fe7af315f10c6290622436bd6ea0ae4f",
      "bytes": 76077
    },
    {
      "blob": "0e6940925d04ed18948f7160d24cac93754ea4ca",
      "sha256": "f60800f98e4a61bcae518796be93d9b3c0ddd39626f1bd9d1d9acd751efdd352",
      "bytes": 25357
    },
    {
      "blob": "4aeab368b0700c0c6e2eb740f6b9a302812bfbdc",
      "sha256": "2a0de2375fad6cd2861df7f8f5ca2f1a2bf2ea3e1d6dc0673b4a745e8f3a0681",
      "bytes": 26302
    }
  ],
  "alias_records": [
    {
      "old": "certificate_mem",
      "name": "ten_certificate_mem",
      "args": "i wanted s t next hc hn",
      "original_header": "private theorem certificate_mem (i wanted : Nat) (s t : Frame)\n    (next : List Frame) (hc : Certificate i wanted s next)\n    (hn : Next i wanted s t) : t ∈ next",
      "source": "theorem ten_certificate_mem (i wanted : Nat) (s t : Frame)\n    (next : List Frame) (hc : Certificate i wanted s next)\n    (hn : Next i wanted s t) : t ∈ next :=\n  certificate_mem i wanted s t next hc hn\n"
    },
    {
      "old": "next_mem",
      "name": "ten_next_mem",
      "args": "n hn s t hs hst",
      "original_header": "private theorem next_mem (n : Nat) (hn : n < 7) (s t : Frame)\n    (hs : s ∈ level n) (hst : Next (n+1) 9 s t) :\n    t ∈ level (n+1)",
      "source": "theorem ten_next_mem (n : Nat) (hn : n < 7) (s t : Frame)\n    (hs : s ∈ level n) (hst : Next (n+1) 9 s t) :\n    t ∈ level (n+1) :=\n  next_mem n hn s t hs hst\n"
    },
    {
      "old": "physical_initial",
      "name": "ten_physical_initial",
      "args": "L p v1 v2 v3 v4 u w z y x r h",
      "original_header": "private theorem physical_initial (L : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r) :\n    physicalFrame L 1 v1 v2 v3 v4 u w z y x r = initial",
      "source": "theorem ten_physical_initial (L : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r) :\n    physicalFrame L 1 v1 v2 v3 v4 u w z y x r = initial :=\n  physical_initial L p v1 v2 v3 v4 u w z y x r h\n"
    },
    {
      "old": "physical_next",
      "name": "ten_physical_next",
      "args": "wanted L i p v1 v2 v3 v4 u w z y x r h hi0 hi hemitted",
      "original_header": "private theorem physical_next (wanted L i : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r)\n    (hi0 : 0 < i) (hi : i < L-3) (hemitted : p i = wanted) :\n    Next i wanted (physicalFrame L i v1 v2 v3 v4 u w z y x r)\n      (physicalFrame L (i+1) v1 v2 v3 v4 u w z y x r)",
      "source": "theorem ten_physical_next (wanted L i : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r)\n    (hi0 : 0 < i) (hi : i < L-3) (hemitted : p i = wanted) :\n    Next i wanted (physicalFrame L i v1 v2 v3 v4 u w z y x r)\n      (physicalFrame L (i+1) v1 v2 v3 v4 u w z y x r) :=\n  physical_next wanted L i p v1 v2 v3 v4 u w z y x r h hi0 hi hemitted\n"
    },
    {
      "old": "outer_one_forces_overflow_ten",
      "name": "outer_one_overflow_ten",
      "args": "q N ha hp",
      "original_header": "private theorem outer_one_forces_overflow_ten (q : Nat → Nat) (N : Nat)\n    (ha : Admissible N q) (hp : nextColumns q N 0 = 1) :\n    carry q N = 1 ∧ q 0 = 10",
      "source": "theorem outer_one_overflow_ten (q : Nat → Nat) (N : Nat)\n    (ha : Admissible N q) (hp : nextColumns q N 0 = 1) :\n    carry q N = 1 ∧ q 0 = 10 :=\n  outer_one_forces_overflow_ten q N ha hp\n"
    }
  ],
  "copied_span": "  have rows := Actual196AZeroTaggedClock.joined_rows t L 0\n    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined (by omega) hhead\n  have hthree := hjoined.2\n  obtain ⟨_hj,_he7,_he8,he9,_hc7,_hp7,_hsecond,_hc8,_hp8,_hc9,hp9,\n    _hs7,_hs8,_hs9⟩ := hthree\n  have h8 : eighthGrowth 0 = 0 := rfl\n  have h9 : ninthGrowth 0 = 0 := rfl\n  simp only [h8,h9,Nat.sub_zero] at he9 hp9\n  obtain ⟨e10,K,he10,hW,hcols⟩ :=\n    ZeroGapASecondActual.previous_columns (t-6-3) (L-2) e9 (by omega) he9\n  let p := columnSum d L\n  let v1 := columnSum e1 L\n  let v2 := columnSum e2 L\n  let v3 := columnSum e3 L\n  let v4 := columnSum e4 L\n  let u := columnSum e5 (L-1)\n  let w := columnSum e6 (L-2)\n  let z := columnSum e7 (L-2)\n  let y := columnSum e8 (L-2)\n  let x := columnSum e9 (L-2)\n  let r := columnSum e10 K\n  change nextWidth r K = L-2 at hW\n  change (∀ i, i < L-2 → nextColumns r K i = x i) at hcols\n  have ha : Admissible K r := canonical_admissible _ _ _ he10\n  have hp0 : nextColumns r K 0 = 1 :=\n    (hcols 0 (by omega)).trans hp9.1\n  obtain ⟨hc,hr0⟩ := outer_one_forces_overflow_ten r K ha hp0\n  have hKL : K = L-3 := by\n    have hw := hW\n    simp only [nextWidth,hc,Nat.one_ne_zero,if_false] at hw\n    omega\n  subst K\n  have hten : TenRows L p v1 v2 v3 v4 u w z y x r :=\n    ⟨rows,ha,hc,hr0,hcols⟩\n",
  "old_six_blob": "4aeab368b0700c0c6e2eb740f6b9a302812bfbdc"
}
