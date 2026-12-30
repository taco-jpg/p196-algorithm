{
  "schema": "p196.hnine-low-ninth.metadata-helper.v1",
  "function": "function checkLowNinth(input,H,E){\n const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const check=(label,ok)=>rows.push({label,pass:!!ok});\n const norm=s=>s.replace(/\\s+/g,\"\");\n const {sources,targets,docs,oldSources,utilities,savedRows,terminalExpansion,providers,basis,historyMap,originalMap}=input;\n check(\"three sources\",sources.length===3&&targets.length===3);\n check(\"forty declarations\",sources.reduce((n,s)=>n+s.declarations.length,0)===40);\n check(\"eleven exports\",sources.reduce((n,s)=>n+s.ordered_public_endpoints.length,0)===11);\n for(let i=0;i<sources.length;i++){\n  const s=sources[i],t=targets[i],parsed=E(s.complete_source);\n  check(s.module+\" full source identity\",eq(H(s.complete_source),s.source));\n  check(s.module+\" exact parsed declarations\",eq(parsed,s.declarations));\n  check(s.module+\" declared namespace\",eq([...s.complete_source.matchAll(/^namespace\\s+(\\S+)\\s*$/gm)].map(x=>x[1]),[s.namespace]));\n  check(s.module+\" imports\",eq([...s.complete_source.matchAll(/^import\\s+(\\S+)\\s*$/gm)].map(x=>x[1]),s.imports));\n  check(s.module+\" no prohibited admitted syntax\",!/\\b(?:sorry|admit|native_decide)\\b|^\\s*(?:axiom|unsafe\\s+(?:def|theorem))\\b/m.test(s.complete_source));\n  check(s.module+\" unchanged safe options\",s.complete_source.includes(\"set_option autoImplicit false\")&&s.complete_source.includes(\"set_option Elab.async false\")&&!s.complete_source.includes(\"warningAsError false\"));\n  const pub=parsed.filter(d=>d.kind===\"theorem\"&&d.visibility===\"public\");\n  check(s.module+\" public order\",eq(pub.map(d=>s.namespace+\".\"+d.name),s.ordered_public_endpoints));\n  check(s.module+\" source print order\",eq([...s.complete_source.matchAll(/^#print axioms (\\S+)$/gm)].map(x=>x[1].includes(\".\")?x[1]:s.namespace+\".\"+x[1]),s.ordered_public_endpoints));\n  check(s.module+\" target identity\",eq(t.source,s.source)&&t.module===s.module&&t.namespace===s.namespace);\n  check(s.module+\" target imports\",eq(t.imports,s.imports));\n  check(s.module+\" target exports\",eq(t.endpoints,s.ordered_public_endpoints));\n  check(s.module+\" native zero\",t.native_status===\"NEVER_STARTED\"&&t.current_source_invocations===0&&t.prior_source_invocation_count===0&&t.expected_object===null);\n  check(s.module+\" audit identity\",eq(H(s.audit.complete_text),s.audit.pin));\n  check(s.module+\" audit controls\",[\"set_option autoImplicit false\",\"set_option Elab.async false\",\"set_option pp.deepTerms true\",\"set_option pp.maxSteps 1000000\"].every(x=>s.audit.complete_text.includes(x)));\n  check(s.module+\" all literal assertions\",([...s.audit.complete_text.matchAll(/^example :/gm)]).length===pub.length);\n  check(s.module+\" audit ordered check\",eq([...s.audit.complete_text.matchAll(/^#check @(\\S+)$/gm)].map(x=>x[1]),s.ordered_public_endpoints));\n  check(s.module+\" audit ordered axiom print\",eq([...s.audit.complete_text.matchAll(/^#print axioms (\\S+)$/gm)].map(x=>x[1]),s.ordered_public_endpoints));\n  for(const d of parsed){\n   check(s.module+\" \"+d.name+\" header\",eq(H(d.header),d.header_pin));\n   check(s.module+\" \"+d.name+\" complete declaration\",eq(H(d.complete_text),d.complete_pin));\n  }\n }\n const core=sources[0];\n for(const u of utilities){\n  const d=core.declarations.find(x=>x.name===u.name);\n  check(\"exact attributed utility \"+u.name,d.complete_text===u.complete_declaration);\n }\n const td=core.declarations.find(x=>x.name===\"terminalTwelvePredecessors\").complete_text;\n const list=JSON.parse(td.slice(td.indexOf(\":=\")+2).trim());\n const newrow=terminalExpansion.result.rows[0];\n check(\"single saved new terminal row\",terminalExpansion.result.rows.length===1&&eq(newrow.p,[1,4,6,5,7,15,5,8,12]));\n check(\"all eight terminal predecessors retained\",eq(list,newrow.predecessors)&&list.length===8);\n const hp=core.declarations.find(x=>x.name===\"low_ninth_inverse_rows\").header;\n check(\"terminal inverse equality explicit\",norm(hp).includes(\"prefixPredecessors[1,4,6,5,7,15,5,8,12]=terminalTwelvePredecessors\"));\n const oldRoots=[[2,8,12,10,15,10,11,17,5],[4,17,5,2,12,2,4,15,11],[9,14,11,5,4,5,9,11,3],[9,14,11,5,4,5,9,11,4]];\n for(const p of oldRoots){const r=savedRows.selected.find(x=>eq(x.p,p));check(\"saved row literal \"+JSON.stringify(p),r?.saved&&norm(hp).includes(\"prefixPredecessors\"+JSON.stringify(p)+\"=\"+JSON.stringify(r.row.predecessors)));}\n check(\"five kernel equalities only\",core.complete_source.includes(\"refine ⟨?_,?_,?_,?_,?_,?⟩\")===false&&core.complete_source.includes(\"refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel\"));\n check(\"accepted689 start8 exact actual invocation\",core.complete_source.includes(\"q (columnSum d L) K L 8 haq (canonical_admissible _ _ _ hd)\\n    hLK (by omega) hg hmap hq8 hl9 hr9\"));\n check(\"actual terminal old carry output\",core.declarations.find(x=>x.name===\"actual_terminal_twelve_reverse_nine_zero\").header.includes(\"DecimalDigits.carry (columnSum d L) (L-9)=0\"));\n check(\"actual nongrowing uses same terminal witness\",core.complete_source.includes(\"actual_terminal_twelve_reverse_nine_zero (t-1) K e hK he hmem\"));\n check(\"actual predecessor retains full map\",core.declarations.find(x=>x.name===\"actual_nine_predecessor_with_maps\").header.includes(\"∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i\"));\n check(\"actual predecessor retains strict age\",core.declarations.find(x=>x.name===\"actual_nine_predecessor_with_maps\").header.includes(\"9≤K ∧ t-1<t\"));\n check(\"unconditional actual input guards unchanged shape\",core.declarations.find(x=>x.name===\"actual_hnine_parent_low_ninth_at_most_two\").header.endsWith(\"(hx : 1≤x ∧ x≤4) : x≤2\"));\n const rename=(s,m)=>s.replace(/\\b[A-Za-z_][A-Za-z0-9_]*\\b/g,x=>m[x]??x);\n const oldH=E(oldSources[1].complete_source),newH=E(sources[1].complete_source);\n for(const d of oldH){\n  const nd=newH.find(x=>x.name===historyMap[d.name]);\n  check(\"history declaration present \"+d.name,!!nd);\n  if(d.name===\"SameHNineParentSmallNinthPredecessorCoupling\"||d.name===\"refine_same_hnine_parent_small_ninth\")continue;\n  check(\"exact history identifier lift \"+d.name,rename(d.complete_text,historyMap)===nd.complete_text);\n }\n const oldO=oldSources[2].complete_source.slice(oldSources[2].complete_source.indexOf(\"namespace \"));\n const newO=sources[2].complete_source.slice(sources[2].complete_source.indexOf(\"namespace \"));\n check(\"whole original namespace exact identifier adaptation\",rename(oldO,originalMap)===newO);\n check(\"history preserves entire prior source\",sources[1].complete_source.includes(\"SameHNineParentSmallNinthPredecessorCoupling t K L M k h U Q P F A E D S ∧\"));\n check(\"same unchanged zero guards and bound2\",sources[1].complete_source.includes(\"b=0 → s=0 → columnSum r T 8≤2\"));\n check(\"oldfour used on same witnesses\",sources[1].complete_source.includes(\"⟨hlower,hfour hc hd hAr hb0 hs0⟩\"));\n check(\"final sole FirstHit premise\",sources[2].declarations.find(x=>x.name===\"first_hit_k1_c2_bone_hnine_outer_low_ninth\").header.includes(\"(hseg : FirstHitSegment t W L g d) :\"));\n check(\"final same original witness\",sources[2].complete_source.includes(\"obtain ⟨p,K,old⟩ := first_hit_k1_c2_bone_hnine_outer_small_ninth t W L g d hseg\"));\n const bm=new Map(basis.map(x=>[x.module,x])),seen=new Set();\n for(const r of providers){\n  check(\"accepted provider full row \"+r.module,eq(r,bm.get(r.module)));\n  check(\"accepted provider topological \"+r.module,r.imports.every(n=>seen.has(n)||n===\"Std\"||n===\"Lean\"||n.startsWith(\"Init.\")));\n  seen.add(r.module);\n }\n check(\"standalone all imports accepted\",core.imports.every(n=>seen.has(n)));\n check(\"standalone current source absent accepted\",!bm.has(core.module));\n check(\"one standalone target only\",targets[0].frontier_selection===\"STANDALONE_ACCEPTED_ONLY_FIRST_NATIVE_AFTER_PEER\"&&targets.slice(1).every(t=>t.frontier_selection===\"DEFERRED_ORIGINAL_HISTORY_CONSUMER\"));\n check(\"forty-two complete defining docs\",docs.length===42);\n for(const doc of docs.slice(-3)){\n  check(\"new immediate defining doc \"+doc.module,eq(H(doc.complete_source),doc.source));\n  for(const s of doc.selected_interfaces){\n   check(\"new immediate exact span \"+doc.module+\".\"+s.name,doc.complete_source.slice(s.start,s.end_exclusive).trimEnd()===s.complete_declaration.trimEnd()&&eq(H(s.header),s.header_pin)&&eq(H(s.complete_declaration),s.complete_declaration_pin));\n  }\n }\n return {schema:\"p196.hnine-low-ninth.author-source-api-bindings.v1\",rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,counts:{sources:3,declarations:40,exports:11,standalone_sources:1,standalone_exports:4,accepted_providers:providers.length,complete_docs:docs.length,selected_api_spans:docs.reduce((n,d)=>n+d.selected_interfaces.length,0)},operations:{inverse_calls:0,native_calls:0,provider_operations:0,codec_operations:0},qualification:\"Current literal/source/API bindings only. Saved original inverse rows reused without evaluation; the prior one new terminal expansion remains separately recorded. No prior source/native review is repeated.\"};\n}",
  "identity_helper": "0fb8e5a85d562efffaa854fbafbd40f34dff4ca1",
  "declaration_parser": "function declarations(raw){\n const hits=[...raw.matchAll(/^(private )?(noncomputable )?(def|inductive|structure|theorem)\\s+([A-Za-z0-9_]+)/gm)];\n const boundary=[...raw.matchAll(/^(?:#print axioms|end )/gm)].map(m=>m.index);\n return hits.map((m,i)=>{const start=m.index;let end=hits[i+1]?.index??raw.length;for(const p of boundary)if(p>start&&p<end)end=p;const complete_text=raw.slice(start,end).trimEnd();end=start+complete_text.length;let cut;\n if(m[3]===\"structure\")cut=complete_text.indexOf(\" where\");\n else if(m[3]===\"inductive\")cut=complete_text.indexOf(\"\\n  |\");\n else cut=complete_text.indexOf(\":=\");\n const header=(cut<0?complete_text:complete_text.slice(0,cut)).trimEnd();\n return{name:m[4],kind:m[3],visibility:m[1]?\"private\":\"public\",start,end,line:raw.slice(0,start).split(\"\\n\").length,header,header_pin:H(header),complete_text,complete_pin:H(complete_text)};\n });\n}",
  "input_authorities": {
    "prior_contract": {
      "blob": "6419f91d4dee9c84bb7114b288470a86c4f23203",
      "sha256": "4785dcb07c7de8c163c1fe97facad3cae8808f3d2dcfb6ee8bc4b01e29639293",
      "bytes": 1842051
    },
    "basis": {
      "blob": "716bfe4766577df3baf274d4c21dce7d4deb1ea9",
      "sha256": "bee397cbfd43f2813f205060cb3eaad449a9fbc3845985ec1ed4be2af52cd120",
      "bytes": 1905162
    },
    "provider_descriptor": {
      "blob": "fbe7938ea22dfa1f37e463941f3878a35abc3896",
      "sha256": "309cfdb2bcad333ea2d772f6c8801dad3362ef07d83c61aa6f2af3f7c833eea9",
      "bytes": 799945
    },
    "terminal_expansion": {
      "blob": "fc8d81c52729c93400bd13ffafa2219a58326d8d",
      "sha256": "d8ff1fd5682923138b898e63268e3f8a787ed44b6b98cd30d3181fe503466aff",
      "bytes": 7534
    }
  },
  "execution_count": 1,
  "result": {
    "schema": "p196.hnine-low-ninth.author-source-api-bindings.v1",
    "rows": [
      {
        "label": "three sources",
        "pass": true
      },
      {
        "label": "forty declarations",
        "pass": true
      },
      {
        "label": "eleven exports",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth full source identity",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth exact parsed declarations",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth declared namespace",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth imports",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth no prohibited admitted syntax",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth unchanged safe options",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth public order",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth source print order",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth target identity",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth target imports",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth target exports",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth native zero",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth audit identity",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth audit controls",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth all literal assertions",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth audit ordered check",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth audit ordered axiom print",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth terminalTwelvePredecessors header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth terminalTwelvePredecessors complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth low_ninth_inverse_rows header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth low_ninth_inverse_rows complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth reverse_frame header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth reverse_frame complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth growing_emission header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth growing_emission complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth nongrowing_emission header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth nongrowing_emission complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_nine_nonreflection_width header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_nine_nonreflection_width complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_nine_predecessor_with_maps header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_nine_predecessor_with_maps complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth terminal_predecessor_fields header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth terminal_predecessor_fields complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth head_ten_grows header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth head_ten_grows complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth head_one_nongrowing header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth head_one_nongrowing complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth terminal_delay_reverse header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth terminal_delay_reverse complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth nine_reverse_one header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth nine_reverse_one complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_terminal_twelve_reverse_nine_zero header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_terminal_twelve_reverse_nine_zero complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_two_eight_twelve_terminal_five_impossible header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_two_eight_twelve_terminal_five_impossible complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_four_seventeen_terminal_eleven_impossible header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_four_seventeen_terminal_eleven_impossible complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_hnine_parent_terminal_three_impossible header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_hnine_parent_terminal_three_impossible complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_hnine_parent_terminal_four_impossible header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_hnine_parent_terminal_four_impossible complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_hnine_parent_low_ninth_at_most_two header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineParentLowNinth actual_hnine_parent_low_ninth_at_most_two complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory full source identity",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory exact parsed declarations",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory declared namespace",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory imports",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory no prohibited admitted syntax",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory unchanged safe options",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory public order",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory source print order",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory target identity",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory target imports",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory target exports",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory native zero",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory audit identity",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory audit controls",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory all literal assertions",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory audit ordered check",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory audit ordered axiom print",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory SameHNineParentLowNinthPredecessorCoupling header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory SameHNineParentLowNinthPredecessorCoupling complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory FixedLowNineParentLowNinthSource header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory FixedLowNineParentLowNinthSource complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory FixedLowReturnNineParentLowNinthHistory header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory FixedLowReturnNineParentLowNinthHistory complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory BOneNongrowingUpperNineParentLowNinth header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory BOneNongrowingUpperNineParentLowNinth complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory BOneNongrowingNineParentLowNinthEarlierHistory header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory BOneNongrowingNineParentLowNinthEarlierHistory complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory BOneNineParentLowNinthHistory header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory BOneNineParentLowNinthHistory complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_same_hnine_parent_low_ninth header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_same_hnine_parent_low_ninth complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_fixed_low_nine_parent_low_ninth_source header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_fixed_low_nine_parent_low_ninth_source complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_fixed_low_nine_parent_low_ninth_history header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_fixed_low_nine_parent_low_ninth_history complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_bone_upper_nine_parent_low_ninth header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_bone_upper_nine_parent_low_ninth complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_bone_nine_parent_low_ninth_earlier header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_bone_nine_parent_low_ninth_earlier complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_bone_nine_parent_low_ninth_history header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory refine_bone_nine_parent_low_ninth_history complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory bone_nine_parent_low_ninth_preserves_history header",
        "pass": true
      },
      {
        "label": "P196.Actual196C2BOneHNineOuterLowNinthHistory bone_nine_parent_low_ninth_preserves_history complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth full source identity",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth exact parsed declarations",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth declared namespace",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth imports",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth no prohibited admitted syntax",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth unchanged safe options",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth public order",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth source print order",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth target identity",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth target imports",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth target exports",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth native zero",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth audit identity",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth audit controls",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth all literal assertions",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth audit ordered check",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth audit ordered axiom print",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth C2TerminalBOneHNineOuterLowNinthSource header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth C2TerminalBOneHNineOuterLowNinthSource complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth OriginalC2BOneHNineOuterLowNinthHistory header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth OriginalC2BOneHNineOuterLowNinthHistory complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth IncomingSeventeenC2BOneHNineOuterLowNinth header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth IncomingSeventeenC2BOneHNineOuterLowNinth complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth refine_terminal_bone_hnine_outer_low_ninth header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth refine_terminal_bone_hnine_outer_low_ninth complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth refine_original_c2_bone_hnine_outer_low_ninth header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth refine_original_c2_bone_hnine_outer_low_ninth complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth original_c2_bone_hnine_outer_low_ninth_preserves_history header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth original_c2_bone_hnine_outer_low_ninth_preserves_history complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth incoming_seventeen_c2_bone_hnine_outer_low_ninth header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth incoming_seventeen_c2_bone_hnine_outer_low_ninth complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth incoming_seventeen_c2_bone_hnine_outer_low_ninth_preserves_history header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth incoming_seventeen_c2_bone_hnine_outer_low_ninth_preserves_history complete declaration",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth first_hit_k1_c2_bone_hnine_outer_low_ninth header",
        "pass": true
      },
      {
        "label": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth first_hit_k1_c2_bone_hnine_outer_low_ninth complete declaration",
        "pass": true
      },
      {
        "label": "exact attributed utility reverse_frame",
        "pass": true
      },
      {
        "label": "exact attributed utility growing_emission",
        "pass": true
      },
      {
        "label": "exact attributed utility nongrowing_emission",
        "pass": true
      },
      {
        "label": "single saved new terminal row",
        "pass": true
      },
      {
        "label": "all eight terminal predecessors retained",
        "pass": true
      },
      {
        "label": "terminal inverse equality explicit",
        "pass": true
      },
      {
        "label": "saved row literal [2,8,12,10,15,10,11,17,5]",
        "pass": true
      },
      {
        "label": "saved row literal [4,17,5,2,12,2,4,15,11]",
        "pass": true
      },
      {
        "label": "saved row literal [9,14,11,5,4,5,9,11,3]",
        "pass": true
      },
      {
        "label": "saved row literal [9,14,11,5,4,5,9,11,4]",
        "pass": true
      },
      {
        "label": "five kernel equalities only",
        "pass": true
      },
      {
        "label": "accepted689 start8 exact actual invocation",
        "pass": true
      },
      {
        "label": "actual terminal old carry output",
        "pass": true
      },
      {
        "label": "actual nongrowing uses same terminal witness",
        "pass": true
      },
      {
        "label": "actual predecessor retains full map",
        "pass": true
      },
      {
        "label": "actual predecessor retains strict age",
        "pass": true
      },
      {
        "label": "unconditional actual input guards unchanged shape",
        "pass": true
      },
      {
        "label": "history declaration present SameHNineParentSmallNinthPredecessorCoupling",
        "pass": true
      },
      {
        "label": "history declaration present FixedLowNineParentSmallNinthSource",
        "pass": true
      },
      {
        "label": "exact history identifier lift FixedLowNineParentSmallNinthSource",
        "pass": true
      },
      {
        "label": "history declaration present FixedLowReturnNineParentSmallNinthHistory",
        "pass": true
      },
      {
        "label": "exact history identifier lift FixedLowReturnNineParentSmallNinthHistory",
        "pass": true
      },
      {
        "label": "history declaration present BOneNongrowingUpperNineParentSmallNinth",
        "pass": true
      },
      {
        "label": "exact history identifier lift BOneNongrowingUpperNineParentSmallNinth",
        "pass": true
      },
      {
        "label": "history declaration present BOneNongrowingNineParentSmallNinthEarlierHistory",
        "pass": true
      },
      {
        "label": "exact history identifier lift BOneNongrowingNineParentSmallNinthEarlierHistory",
        "pass": true
      },
      {
        "label": "history declaration present BOneNineParentSmallNinthHistory",
        "pass": true
      },
      {
        "label": "exact history identifier lift BOneNineParentSmallNinthHistory",
        "pass": true
      },
      {
        "label": "history declaration present refine_same_hnine_parent_small_ninth",
        "pass": true
      },
      {
        "label": "history declaration present refine_fixed_low_nine_parent_small_ninth_source",
        "pass": true
      },
      {
        "label": "exact history identifier lift refine_fixed_low_nine_parent_small_ninth_source",
        "pass": true
      },
      {
        "label": "history declaration present refine_fixed_low_nine_parent_small_ninth_history",
        "pass": true
      },
      {
        "label": "exact history identifier lift refine_fixed_low_nine_parent_small_ninth_history",
        "pass": true
      },
      {
        "label": "history declaration present refine_bone_upper_nine_parent_small_ninth",
        "pass": true
      },
      {
        "label": "exact history identifier lift refine_bone_upper_nine_parent_small_ninth",
        "pass": true
      },
      {
        "label": "history declaration present refine_bone_nine_parent_small_ninth_earlier",
        "pass": true
      },
      {
        "label": "exact history identifier lift refine_bone_nine_parent_small_ninth_earlier",
        "pass": true
      },
      {
        "label": "history declaration present refine_bone_nine_parent_small_ninth_history",
        "pass": true
      },
      {
        "label": "exact history identifier lift refine_bone_nine_parent_small_ninth_history",
        "pass": true
      },
      {
        "label": "history declaration present bone_nine_parent_small_ninth_preserves_history",
        "pass": true
      },
      {
        "label": "exact history identifier lift bone_nine_parent_small_ninth_preserves_history",
        "pass": true
      },
      {
        "label": "whole original namespace exact identifier adaptation",
        "pass": true
      },
      {
        "label": "history preserves entire prior source",
        "pass": true
      },
      {
        "label": "same unchanged zero guards and bound2",
        "pass": true
      },
      {
        "label": "oldfour used on same witnesses",
        "pass": true
      },
      {
        "label": "final sole FirstHit premise",
        "pass": true
      },
      {
        "label": "final same original witness",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.PrefixCertificate",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.PrefixCertificate",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.PrefixInverse",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.PrefixInverse",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.LongRowsBase",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.LongRowsBase",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.FastInverse",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.FastInverse",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.FastRowsBase",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.FastRowsBase",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent117P2641.Agent124FastPred",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent117P2641.Agent124FastPred",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapA",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapA",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapB",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapB",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Foundations.LychrelDigitSums",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Foundations.LychrelDigitSums",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.ActualPrefix",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.ActualPrefix",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapBActual",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapBActual",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapAActual",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapAActual",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.PalindromeBridge",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.PalindromeBridge",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.ShortBoundary",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.ShortBoundary",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent104P620Witness.Agent124PrefixK",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent104P620Witness.Agent124PrefixK",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapBWhole",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapBWhole",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapAWhole",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapAWhole",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapAImageWidth",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapAImageWidth",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent117P2641.Agent124PrefixR",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent117P2641.Agent124PrefixR",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent117P2641.Agent124CodeCert",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent117P2641.Agent124CodeCert",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Data000",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Data000",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Data001",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Data001",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Tree",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Tree",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent117P2641.Agent124LeadOne",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent117P2641.Agent124LeadOne",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent117P2641.Agent124PrefixL",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent117P2641.Agent124PrefixL",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.Agent124Forward",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.Agent124Forward",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Fwd000",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Fwd000",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Fwd001",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Fwd001",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Fwd002",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Fwd002",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Fwd003",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Fwd003",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Branch",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Branch",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Agent124ForwardInvariant.A124W3Final",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Agent124ForwardInvariant.A124W3Final",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ForwardPrefix",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ForwardPrefix",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix11011",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix11011",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix1011Fifth",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix1011Fifth",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Boundary",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Boundary",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix10101SixthData",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix10101SixthData",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix10101SixthRows0",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix10101SixthRows0",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix10101SixthRows1",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix10101SixthRows1",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix10101SixthRows2",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix10101SixthRows2",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix10101SixthRows3",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix10101SixthRows3",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix10101SixthShort",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix10101SixthShort",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix10101Sixth",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix10101Sixth",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix1100Sixth",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix1100Sixth",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.DigitBoundary",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.DigitBoundary",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.SixthBoundary",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.SixthBoundary",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhData",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhData",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows0",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows0",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows1",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows1",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows2",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows2",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows3",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows3",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows4",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows4",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows5",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows5",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows6",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows6",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows7",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows7",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows8",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows8",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows9",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows9",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows10",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows10",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows11",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows11",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows12",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows12",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows13",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows13",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows14",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows14",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhRows15",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhRows15",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortBase",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortBase",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices0",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices0",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices1",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices1",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices2",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices2",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices3",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices3",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices4",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices4",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices5",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices5",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices6",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices6",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices7",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices7",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices8",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices8",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShortSlices9",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShortSlices9",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001SeventhShort",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001SeventhShort",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.Prefix101001Seventh",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.Prefix101001Seventh",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.SeventhBoundary",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.SeventhBoundary",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapCoverage",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapCoverage",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGap196",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGap196",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapBImageWidth",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapBImageWidth",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGap196Strong",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGap196Strong",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapASecond",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapASecond",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Overflow.ZeroGapASecondActual",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Overflow.ZeroGapASecondActual",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingElevenAncestryCore",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingElevenAncestryCore",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneGrowingRestriction",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneGrowingRestriction",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneLowReturnObstruction",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneLowReturnObstruction",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneThreeStepMode",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneThreeStepMode",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneLowFourStepMode",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneLowFourStepMode",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceEighteenBranch",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceEighteenBranch",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceEighteenModes",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceEighteenModes",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceEighteenRestriction",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceEighteenRestriction",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceEighteenZeroRestriction",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceEighteenZeroRestriction",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneLowFourthRowShape",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneLowFourthRowShape",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneLowFifthContinuation",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneLowFifthContinuation",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceNineReturnSlice01",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceNineReturnSlice01",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceNineReturnSlice02",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceNineReturnSlice02",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceNineReturnSlice03",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceNineReturnSlice03",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceNineReturnSlice04",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceNineReturnSlice04",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceNineReturnSlice05",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceNineReturnSlice05",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceNineReturnSlice06",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceNineReturnSlice06",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceNineReturnSlice07",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceNineReturnSlice07",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceNineReturnSlice08",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceNineReturnSlice08",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196FourteenSourceEighteenZeroReturnStructure",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196FourteenSourceEighteenZeroReturnStructure",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Actual196SourceNineE8ConstrainedEighthExclusions",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Actual196SourceNineE8ConstrainedEighthExclusions",
        "pass": true
      },
      {
        "label": "accepted provider full row P196.Direct196Nongrowth.GrowingZeroLowNineTail",
        "pass": true
      },
      {
        "label": "accepted provider topological P196.Direct196Nongrowth.GrowingZeroLowNineTail",
        "pass": true
      },
      {
        "label": "standalone all imports accepted",
        "pass": true
      },
      {
        "label": "standalone current source absent accepted",
        "pass": true
      },
      {
        "label": "one standalone target only",
        "pass": true
      },
      {
        "label": "forty-two complete defining docs",
        "pass": true
      },
      {
        "label": "new immediate defining doc P196.Actual196C2BOneHNineParentNinthSmall",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.BreaksNineOuterReflection",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.NineAncestorDead",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.excludedNinthRoots",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead000",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead001",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead002",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead003",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead004",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead005",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead006",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead007",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead008",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.dead009",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.excluded_ninth_roots_dead",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.actual_nine_nonreflection_width",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.actual_nine_predecessor",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.nine_ancestor_dead_actual_impossible",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineParentNinthSmall.actual_hnine_parent_zero_zero_ninth_small",
        "pass": true
      },
      {
        "label": "new immediate defining doc P196.Actual196C2BOneHNineOuterSmallNinthHistory",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.SameHNineParentSmallNinthPredecessorCoupling",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.FixedLowNineParentSmallNinthSource",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.FixedLowReturnNineParentSmallNinthHistory",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.BOneNongrowingUpperNineParentSmallNinth",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.BOneNongrowingNineParentSmallNinthEarlierHistory",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.BOneNineParentSmallNinthHistory",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.refine_same_hnine_parent_small_ninth",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.refine_fixed_low_nine_parent_small_ninth_source",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.refine_fixed_low_nine_parent_small_ninth_history",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.refine_bone_upper_nine_parent_small_ninth",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.refine_bone_nine_parent_small_ninth_earlier",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.refine_bone_nine_parent_small_ninth_history",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196C2BOneHNineOuterSmallNinthHistory.bone_nine_parent_small_ninth_preserves_history",
        "pass": true
      },
      {
        "label": "new immediate defining doc P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.C2TerminalBOneHNineOuterSmallNinthSource",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.OriginalC2BOneHNineOuterSmallNinthHistory",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.IncomingSeventeenC2BOneHNineOuterSmallNinth",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.refine_terminal_bone_hnine_outer_small_ninth",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.refine_original_c2_bone_hnine_outer_small_ninth",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.original_c2_bone_hnine_outer_small_ninth_preserves_history",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.incoming_seventeen_c2_bone_hnine_outer_small_ninth",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.incoming_seventeen_c2_bone_hnine_outer_small_ninth_preserves_history",
        "pass": true
      },
      {
        "label": "new immediate exact span P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth.first_hit_k1_c2_bone_hnine_outer_small_ninth",
        "pass": true
      }
    ],
    "passed": 444,
    "failed": 0,
    "counts": {
      "sources": 3,
      "declarations": 40,
      "exports": 11,
      "standalone_sources": 1,
      "standalone_exports": 4,
      "accepted_providers": 108,
      "complete_docs": 42,
      "selected_api_spans": 243
    },
    "operations": {
      "inverse_calls": 0,
      "native_calls": 0,
      "provider_operations": 0,
      "codec_operations": 0
    },
    "qualification": "Current literal/source/API bindings only. Saved original inverse rows reused without evaluation; the prior one new terminal expansion remains separately recorded. No prior source/native review is repeated."
  },
  "qualification": "Current metadata only; no old source/native or inverse repetition."
}
