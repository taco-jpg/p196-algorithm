{
  "schema": "p196-actual196-tag2-small-return-data-helpers-v1",
  "scope": "Text and scalar only; never invokes Lean or a proof gate.",
  "source_audit": "function auditShortActualData() {\n  const F=k=>Function(\"return (\"+load(k)+\")\")(), P=F(\"Gate10GitTextPinFunction\"), ex=F(\"M4Physical:ExtractFunction\");\n  const checks=[], C=(name,pass,details=null)=>{checks.push({name,pass:!!pass,...(details===null?{}:{details})});};\n  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n  const desc=[\n    [\"ShortActual:CatalogueSource\",\"P196.Actual196AZeroTagTwoSmallReturnCatalogue\",[\"P196.Actual196AZeroTagTwoFourteenActual\",\"P196.Actual196AZeroTagTwoSmallReturnFinite\",\"P196.Actual196SmallPairPredecessors\"],[\"actual_older_catalogue\"]],\n    [\"OtherShort:Source\",\"P196.Actual196AZeroTagTwoOtherSmallReturnFinite\",[\"P196.Actual196AZeroTagTwoFourteenClock\"],[\"no_four_or_five_nines\"]],\n    [\"ShortActual:MainSource\",\"P196.Actual196AZeroTagTwoSmallReturnActual\",[\"P196.Actual196AZeroTagTwoSmallReturnCatalogue\",\"P196.Actual196AZeroTagTwoOtherSmallReturnFinite\",\"P196.Actual196AZeroTenClockGapBound\"],[\"joined_tag_two_no_second_or_third\",\"actual_A0_tag_two_gap_one\"]]\n  ];\n  const sources=[];\n  for(const [key,module,imports,prints] of desc){\n    const v=load(key),s=v.raw;\n    C(module+\" exact full source pin\",same(P(s),v.pin),v.pin);\n    C(module+\" exact imports\",same([...s.matchAll(/^import\\s+(\\S+)$/gm)].map(x=>x[1]),imports));\n    C(module+\" exact print names\",same([...s.matchAll(/^#print axioms\\s+(\\S+)$/gm)].map(x=>x[1]),prints));\n    C(module+\" deployed lexical guard\",!/\\b(sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s/m.test(s));\n    C(module+\" no proof placeholder\",!/\\b(?:sorry|admit)\\b|\\{\\{|\\}\\}/.test(s));\n    for(const option of [\"set_option autoImplicit false\",\"set_option Elab.async false\",\"set_option maxRecDepth 100000\",\"set_option maxHeartbeats 4000000\"]) C(module+\" \"+option,s.includes(option));\n    const names=[...s.matchAll(/^(?:private\\s+)?(?:theorem|def|structure|abbrev)\\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);\n    C(module+\" no duplicate local declaration\",new Set(names).size===names.length);\n    sources.push({key,module,source:v.pin,imports,prints,declarations:names.map(name=>{const span=ex(s,name);if(!span||span.text.includes(\"NOT FOUND\"))throw Error(\"decl \"+name);return{name,span,pin:P(span.text)};})});\n  }\n  const cat=load(\"Shorter:Catalog\"), choices=load(\"SmallPairs:Choices\"), targets=load(\"SmallPairs:Targets\");\n  const s=load(\"ShortActual:CatalogueSource\").raw,lines=s.split(\"\\n\"), nodes={},ports={},calls=[],edges=[],leaves=[];\n  for(let i=0;i<lines.length;i++){\n    let m=lines[i].match(/actual_pair_before (\\d+) (?:t|\\(t-(\\d+)\\))/);\n    if(m){const n=+m[1],d=m[2]===undefined?1:+m[2]+1;nodes[d]=n;calls.push({n,depth:d,line:i+1});C(\"actual predecessor node \"+n+\" target time\",d>=1&&d<=10&&109-(d-1)>=100,{depth:d,minimumTargetAge:109-d+1});}\n    m=lines[i].match(/have hg(\\d+) : .*?=(\\d+) := congrArg Spec.grow (hchoice\\d+|hc\\d+_(\\d+))/);\n    if(m){\n      const d=+m[1],g=+m[2],which=m[4]===undefined?0:+m[4],n=nodes[d];\n      const hp=lines[i+1].match(/have hp\\d+ : .*? 0=(\\d+) ∧ .*? 1=(\\d+) := by/);\n      C(\"growth projection followed by exact pair at line \"+(i+1),!!hp);\n      if(!hp)continue;\n      const val={grow:g,prefix:[+hp[1],+hp[2]]};ports[d]=val;\n      C(\"node \"+n+\" choice \"+which+\" exact full Spec\",same(choices[n]?.[which],val),{depth:d,line:i+1,value:val});\n      C(\"node \"+n+\" pair projection bound\",lines[i+2].includes(\"congrArg Spec.prefix\"));\n      C(\"node \"+n+\" width rewrite bound\",lines[i+4].includes(`rw [hg${d}] at hsum${d}`));\n      C(\"node \"+n+\" fit uses same width/growth/pair\",lines[i+5].includes(`fit_two_api K${d} ${g} ${val.prefix[0]} ${val.prefix[1]} (columnSum e${d} K${d})`));\n      edges.push({n,choice:which,depth:d,line:i+1,value:val});\n    }\n    m=lines[i].match(/have hchain : PhysicalChain \\(older (\\d+)\\) \\[(.*?)\\] \\(columnSum d L\\)/);\n    if(m){\n      const k=+m[1],rowids=[...m[2].matchAll(/⟨K(\\d+),columnSum e(\\d+) K(\\d+)⟩/g)].map(a=>[+a[1],+a[2],+a[3]]);\n      const d=cat[k].length,expected=Array.from({length:d},(_,j)=>[d-j,d-j,d-j]);\n      C(\"leaf \"+k+\" exact chronological row identities\",same(rowids,expected),rowids);\n      C(\"leaf \"+k+\" exact selected prefix/growth path\",same(rowids.map(a=>ports[a[0]]),cat[k].extra),cat[k].extra);\n      const next=s.indexOf(\"have hchain\",s.indexOf(lines[i])+lines[i].length);\n      const segment=lines.slice(i,lines.findIndex((l,j)=>j>i&&/have hchain :/.test(l))<0?undefined:lines.findIndex((l,j)=>j>i&&/have hchain :/.test(l))).join(\"\\n\");\n      const chainBlock=segment.slice(0,segment.indexOf(\"have hinit\"));\n      C(\"leaf \"+k+\" complete forward links\",same([...chainBlock.matchAll(/exact hcols(\\d+) i/g)].map(a=>+a[1]),expected.map(a=>a[0])));\n      const canMatches=[...segment.matchAll(/⟨e(\\d+),he(\\d+),rfl⟩/g)].map(a=>[+a[1],+a[2]]);\n      C(\"leaf \"+k+\" every canonical digit witness retained\",same(canMatches,expected.map(a=>[a[0],a[0]])));\n      const widths=[...segment.matchAll(/exact hK(\\d+)/g)].map(a=>+a[1]);\n      C(\"leaf \"+k+\" every width bound retained\",same(widths,expected.map(a=>a[0])));\n      const initLine=segment.split(\"\\n\").find(l=>l.trim().startsWith(\"change [initialCell\"));\n      const cells=[...(initLine||\"\").matchAll(/initialCell (\\d+) \\(columnSum e(\\d+) K(\\d+) 0\\) \\((?:columnSum e(\\d+) K(\\d+) 0|columnSum d L 0)\\)/g)].map(a=>({g:+a[1],row:+a[2],width:+a[3],next:a[4]===undefined?0:+a[4],nextWidth:a[5]===undefined?0:+a[5]}));\n      C(\"leaf \"+k+\" head-cell carries use adjacent same rows\",cells.length===d&&cells.every((c,j)=>c.g===cat[k].extra[j].grow&&c.row===d-j&&c.width===d-j&&c.next===d-j-1&&c.nextWidth===d-j-1));\n      const oldInitDecl=ex(load(\"Shorter:FiniteSource\").raw,\"olderInitial\").text;\n      const literal=oldInitDecl.split(\"\\n\").find(l=>new RegExp(\"^  \\\\| \"+k+\" => \").test(l));\n      const oldInit=[...(literal||\"\").matchAll(/⟨(\\d+),(\\d+),(\\d+)⟩/g)].map(a=>a.slice(1).map(Number));\n      const fresh=cat[k].extra.map((r,j)=>{const a=r.prefix[0],y=j+1<d?cat[k].extra[j+1].prefix[0]:16;return[r.grow===1?a:0,Math.floor(a/10),r.grow===1?1:Math.max(0,y+10*Math.floor(a/10)-2*a)];});\n      C(\"leaf \"+k+\" freshly computed actual initial cells\",same(fresh,oldInit),fresh);\n      const w3=[1,8,10].includes(k);\n      C(\"leaf \"+k+\" exact W3 restriction placement\",w3?segment.includes(`ForwardPrefix.late_prefix_mem (t-${d}) K${d} e${d} he${d}`):!segment.includes(\"ForwardPrefix.late_prefix_mem\"));\n      C(\"leaf \"+k+\" W3 absolute age valid\",!w3||109-d>=100,{requiresW3:w3,minimumAge:109-d});\n      leaves.push({k,rows:d,minimumOldestAge:109-d,requiresW3:w3,row_ids:rowids,initial:fresh});\n    }\n  }\n  C(\"exact twelve classifier applications\",calls.length===12&&new Set(calls.map(a=>a.n)).size===12);\n  C(\"exact full choice edge set\",same(edges.map(e=>[e.n,e.choice]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]),choices.flatMap((c,n)=>c.map((_,j)=>[n,j]))));\n  C(\"exact thirteen leaf ids\",same(leaves.map(x=>x.k).sort((a,b)=>a-b),Array.from({length:13},(_,i)=>i)));\n  const other=load(\"OtherShort:Source\").raw,copies=load(\"OtherShort:Copies\");\n  for(const c of copies){const now=ex(other,c.name);C(\"old finite declaration byte-identical \"+c.name,!!now&&now.text===c.span.text);}\n  C(\"exact fifty-two reused declarations\",copies.length===52);\n  C(\"exact thirty-six closed finite source certificates\",(other.match(/decide \\+kernel/g)||[]).length===36);\n  const follow=F(\"M4Next:FollowFunction\"), lit=load(\"M4Next:LiteralData\"),newReturns=[];\n  for(let r=0;r<lit.levels[\"0:4\"].length;r++)for(let a=0;a<19;a++){const out=follow(lit.specs[0],lit.levels[\"0:4\"][r],5,a),matches=out.filter(x=>x.output===16);const v={state:r,input:a,pass:matches.length===0};newReturns.push(v);C(\"new other return certificate state \"+r+\" input \"+a,v.pass);}\n  C(\"four complete return source declarations\",[0,1,2,3].every(j=>other.includes(`private theorem return_0_4_${j} :`)));\n  for(let r=0;r<4;r++){\n    const span=ex(other,\"return_0_4_\"+r).text;\n    const literal=span.match(/Certificate \\(spec 0\\) 5 16 (\\[[^\\n]+\\]) \\[\\] := by/);\n    const cells=literal?[...literal[1].matchAll(/⟨(\\d+),(\\d+),(\\d+)⟩/g)].map(m=>m.slice(1).map(Number)):[];\n    C(\"new return \"+r+\" exact source state literal and empty target\",same(cells,lit.levels[\"0:4\"][r]),cells);\n    C(\"new return \"+r+\" closed kernel-decide source only\",span.includes(\"decide +kernel\")&&!span.includes(\"sorry\"));\n  }\n  const main=load(\"ShortActual:MainSource\").raw;\n  for(let j=0;j<6;j++){const x=ex(main,\"small_case_\"+j).text;const spec=lit.specs[j];const m=x.match(/change \\[([\\s\\S]*?)\\]=Actual196AZeroTagTwoFourteenClock.initial \\d/);const grow=m?[...m[1].matchAll(/initialCell (\\d+)/g)].map(a=>+a[1]):[];C(\"actual base case \"+j+\" all chronological growth entries\",same(grow,spec.map(a=>a.grow)));C(\"actual base case \"+j+\" width minimum seven\",x.includes(\"7≤a.width\"));C(\"actual base case \"+j+\" exact helper path\",x.includes([1,5].includes(j)?\"physical_no_short_extended\":\"physical_no_short_other\"));const fits=[...x.matchAll(/fit_(one|two|three)_api \\(L-\\d+\\) ([01]) ([\\d ]+) (r\\d+)/g)].map(a=>({grow:+a[2],prefix:a[3].trim().split(/\\s+/).map(Number)}));C(\"actual base case \"+j+\" full original prefix rows\",same(fits,spec.slice(0,spec.length-9)),fits);}\n  C(\"two extended cases preserve canonical witness\",[\"small_case_1\",\"small_case_5\"].every(n=>{const x=ex(main,n).text;return x.includes(\"(hcan13 : Canonical (orbit 196 t) e13 (L-5))\")&&x.includes(\"(hrow13 : r13=columnSum e13 (L-5))\")&&x.includes(\"htime hcan13 hp13 hchain hin\");}));\n  C(\"deep structure has only proof fields\",!ex(main,\"SixteenRows\").text.includes(\"e13 : Nat → Nat\"));\n  C(\"deep retains canonical rows outside Prop structure\",ex(main,\"small_actual_deep\").text.includes(\"∃ r12 r13 e13 : Nat → Nat,\")&&ex(main,\"small_actual_deep\").text.includes(\"Canonical (orbit 196 (t-2)) e13 (L-5)\"));\n  C(\"same e9 feeds actual selectors\",main.includes(\"actual_tag_two_two_before (t-9) (L-3) e9\")&&main.includes(\"small_actual_deep (t-11) L e11\"));\n  C(\"same e13 at exact t-13 used twice\",(main.match(/\\(t-13\\) e13 \\(by omega\\)/g)||[]).length===2);\n  C(\"public joined age122\",ex(main,\"joined_tag_two_no_second_or_third\").text.includes(\"(ht : 122≤t)\"));\n  C(\"public original age126\",ex(main,\"actual_A0_tag_two_gap_one\").text.includes(\"(ht : 126 ≤ t)\"));\n  C(\"same JoinedNine passed to both tagged refinements\",main.includes(\"hjoined hh0 hn\")&&main.includes(\"e9 hjoined\\n        (by omega) hm\"));\n  C(\"exact final conditional tag2 gap1 and overall3\",main.includes(\"(j=0 ∨ (j=2 ∧ m=1)) ∧ m≤3 := by\"));\n  C(\"same four current rows returned\",main.includes(\"exact ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,\"));\n  const chronology={originalA0:126,joined:122,eleventh:111,oldestBase:109,minOlder:99,W3:{1:103,8:100,10:100},physicalColumns:[1,2,3,4,5,6],baseMinWidth:7,olderMinWidth:28};\n  C(\"exact chronological age arithmetic\",chronology.joined===126-4&&chronology.eleventh===126-15&&chronology.oldestBase===126-17&&chronology.minOlder===126-27);\n  C(\"every requested scan column strictly interior\",chronology.physicalColumns.every(i=>i<chronology.baseMinWidth&&i<chronology.olderMinWidth));\n  return {sources,checks,count:checks.length,all_pass:checks.every(c=>c.pass),catalogue:{calls,edges,leaves},new_return_checks:newReturns,chronology,scope:\"Pure text/scalar author bindings only; no Lean, kernel, AST, proof controller or accepted binary invocation.\"};\n}",
  "API_builder": "function buildShortActualAPIs(){\nconst F=k=>Function(\"return (\"+load(k)+\")\")(),P=F(\"Gate10GitTextPinFunction\"),ex=F(\"M4Physical:ExtractFunction\");const bind=[],seen=new Set(),checks=[];\nfunction add(k,n){const v=load(k);if(!v||!v.raw)throw Error(\"source \"+k);const tag=v.pin.blob+\":\"+n;if(seen.has(tag))return;seen.add(tag);const span=ex(v.raw,n);if(!span||span.text.includes(\"NOT FOUND\"))throw Error(\"API \"+n+\" in \"+k);const p=P(v.raw);checks.push({name:\"API full source hash \"+tag,pass:p.blob===v.pin.blob&&p.sha256===v.pin.sha256&&p.bytes===v.pin.bytes});bind.push({name:n,key:k,source:v.pin,span,pin:P(span.text)});}\nfor(const a of load(\"M4Actual:Package\").object.defining_apis)add(a.key,a.name);\nfor(const n of [\"physical_follow\"])add(\"M4Physical:Source\",n);\nfor(const n of [\"fit_one\",\"fit_two\",\"fit_three\",\"headCells\",\"physical_initials\",\"tailSpecs\",\"tailRows\",\"tail_chain\",\"fit_one_api\",\"fit_two_api\",\"fit_three_api\",\"headCells_api\",\"physical_initials_api\",\"tailSpecs_api\",\"tailRows_api\",\"tail_chain_api\",\"actual_A0_tagged_gap_three\"])add(\"M4Actual:AliasesSource\",n);\nfor(const n of [\"targetHead\",\"targetSecond\",\"choices\",\"source_pair_mem\",\"canonical_late_width\",\"actual_pair_before\"])add(\"SmallPairs:Source\",n);\nfor(const n of [\"Cell\",\"Spec\",\"Next\",\"Certificate\",\"follow\",\"certificate_mem\"])add(\"M4Physical:FiniteInterface\",n);\nfor(const n of [\"older\",\"olderInitial\",\"rows\",\"start\",\"Allowed\",\"NextW3\",\"no_four_or_five_nines\"])add(\"Shorter:FiniteSource\",n);\nadd(\"M4Physical:FiniteClock\",\"level\");add(\"M4Combined:TenClock\",\"joined_tag_zero_gap_le_three\");add(\"ShortActual:ForwardPrefix\",\"late_prefix_mem\");\nadd(\"ShortActual:ActualPrefix\",\"wordPrefix_eq_range_map\");add(\"ShortActual:ActualPrefix\",\"wordPrefix\");\nadd(\"Onset14:FoundationSource\",\"numeric196_width_bounds\");add(\"Shorter:CanonicalBridge\",\"canonical_unique\");add(\"W3Route:Forward\",\"Mem\");add(\"W3Route:PrefixCertificate\",\"wordCode\");\nfor(const n of [\"CanonicalRows\",\"chain_input_append\",\"physical_chain_append\",\"physical_cells_append\",\"actual_older_catalogue\"])add(\"ShortActual:CatalogueSource\",n);\nadd(\"OtherShort:Source\",\"no_four_or_five_nines\");\nreturn{schema:\"p196-actual196-tag2-small-return-full-defining-apis-v1\",status:\"AUTHOR_API_BINDING_STRICT_PENDING\",sources:load(\"ShortActual:AuthorAudit\").sources.map(x=>({module:x.module,source:x.source,imports:x.imports,prints:x.prints})),defining_apis:bind,candidate_declarations:load(\"ShortActual:AuthorAudit\").sources.map(x=>({module:x.module,source:x.source,declarations:x.declarations})),checks,source_unchanged_review_reuse:{physical:load(\"M4Physical:IndependentReview\"),actual:load(\"M4Actual:IndependentReview\"),alias_overlay:load(\"M4Actual:AliasIndependentReview\").pin,combined:load(\"M4Combined:IndependentReview\")},scope:\"Full exact defining spans and full candidate declarations only. No Lean elaboration, kernel evaluation, AST, helper execution, accepted object decode or acceptance claim.\"};\n}",
  "declaration_extractor": "function(raw,name,index=0){const hits=[...raw.matchAll(new RegExp(\"^(?:private )?(?:def|theorem|structure|abbrev) \"+name+\"(?=[\\\\s(:])\",\"gm\"))];if(!hits[index])throw Error(name);const start=hits[index].index,tail=raw.slice(start+1),endHit=/\\n(?:private )?(?:def|theorem|structure|abbrev|instance|end|namespace|#print)\\b/.exec(tail),end=endHit?start+1+endHit.index+1:raw.length;return{start,end,text:raw.slice(start,end)};}",
  "scalar_follow": "function(specs,state,i,input){const out=[];function go(k,a,next,bits){if(k===specs.length){out.push({output:a,next,bits});return;}const r=specs[k],s=state[k];if(i<r.prefix.length&&r.prefix[i]!==a)return;for(const b of[0,1]){const p=r.grow===1?s[0]:a;if(s[2]!==Math.floor((p+b)/10))continue;if(!(r.grow===0||b===Math.floor(a/10)||b===Math.floor((a+1)/10)))continue;const y=(a+s[1])%10+(p+b)%10;if(y>18)continue;go(k+1,y,[...next,[r.grow===1?a:0,Math.floor((a+s[1])/10),b]],[...bits,b]);}}go(0,input,[],[]);return out;}",
  "original_scalar_inputs": {
    "specs": {
      "0": [
        {
          "grow": 1,
          "prefix": [
            12
          ]
        },
        {
          "grow": 0,
          "prefix": [
            3,
            11
          ]
        },
        {
          "grow": 0,
          "prefix": [
            7,
            3
          ]
        },
        {
          "grow": 1,
          "prefix": [
            14,
            7,
            3
          ]
        },
        {
          "grow": 0,
          "prefix": [
            5,
            12,
            10
          ]
        },
        {
          "grow": 1,
          "prefix": [
            11,
            5,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8
          ]
        }
      ],
      "1": [
        {
          "grow": 1,
          "prefix": [
            16,
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            7,
            8
          ]
        },
        {
          "grow": 1,
          "prefix": [
            14,
            16,
            3
          ]
        },
        {
          "grow": 0,
          "prefix": [
            5,
            12,
            10
          ]
        },
        {
          "grow": 1,
          "prefix": [
            11,
            5,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8
          ]
        }
      ],
      "2": [
        {
          "grow": 1,
          "prefix": [
            16,
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            7,
            8
          ]
        },
        {
          "grow": 1,
          "prefix": [
            14,
            16,
            12
          ]
        },
        {
          "grow": 0,
          "prefix": [
            5,
            12,
            10
          ]
        },
        {
          "grow": 1,
          "prefix": [
            11,
            5,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8
          ]
        }
      ],
      "3": [
        {
          "grow": 1,
          "prefix": [
            12
          ]
        },
        {
          "grow": 0,
          "prefix": [
            3,
            11
          ]
        },
        {
          "grow": 0,
          "prefix": [
            7,
            3
          ]
        },
        {
          "grow": 1,
          "prefix": [
            14,
            7,
            8
          ]
        },
        {
          "grow": 0,
          "prefix": [
            5,
            12,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            11,
            5,
            11
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8
          ]
        }
      ],
      "4": [
        {
          "grow": 1,
          "prefix": [
            16,
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            7,
            8
          ]
        },
        {
          "grow": 1,
          "prefix": [
            14,
            16,
            8
          ]
        },
        {
          "grow": 0,
          "prefix": [
            5,
            12,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            11,
            5,
            11
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8
          ]
        }
      ],
      "5": [
        {
          "grow": 1,
          "prefix": [
            16,
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            7,
            8
          ]
        },
        {
          "grow": 1,
          "prefix": [
            14,
            16,
            17
          ]
        },
        {
          "grow": 0,
          "prefix": [
            5,
            12,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            11,
            5,
            11
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14,
            15
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8
          ]
        }
      ]
    },
    "levels": {
      "0:4": [
        [
          [
            2,
            0,
            0
          ],
          [
            0,
            1,
            1
          ],
          [
            0,
            0,
            1
          ],
          [
            12,
            1,
            1
          ],
          [
            0,
            0,
            0
          ],
          [
            5,
            0,
            0
          ],
          [
            0,
            1,
            0
          ],
          [
            0,
            0,
            1
          ],
          [
            10,
            1,
            1
          ],
          [
            1,
            0,
            0
          ],
          [
            0,
            0,
            1
          ],
          [
            0,
            0,
            0
          ],
          [
            0,
            1,
            0
          ],
          [
            0,
            0,
            1
          ]
        ],
        [
          [
            2,
            0,
            0
          ],
          [
            0,
            1,
            1
          ],
          [
            0,
            0,
            1
          ],
          [
            12,
            1,
            1
          ],
          [
            0,
            0,
            0
          ],
          [
            5,
            0,
            0
          ],
          [
            0,
            1,
            1
          ],
          [
            0,
            0,
            0
          ],
          [
            11,
            1,
            1
          ],
          [
            2,
            0,
            0
          ],
          [
            0,
            0,
            0
          ],
          [
            0,
            0,
            0
          ],
          [
            0,
            1,
            1
          ],
          [
            0,
            1,
            1
          ]
        ],
        [
          [
            3,
            0,
            0
          ],
          [
            0,
            1,
            1
          ],
          [
            0,
            0,
            1
          ],
          [
            16,
            1,
            1
          ],
          [
            0,
            0,
            1
          ],
          [
            14,
            1,
            1
          ],
          [
            0,
            1,
            0
          ],
          [
            0,
            0,
            1
          ],
          [
            10,
            1,
            1
          ],
          [
            1,
            0,
            0
          ],
          [
            0,
            0,
            1
          ],
          [
            0,
            0,
            0
          ],
          [
            0,
            1,
            0
          ],
          [
            0,
            0,
            1
          ]
        ],
        [
          [
            3,
            0,
            0
          ],
          [
            0,
            1,
            1
          ],
          [
            0,
            0,
            1
          ],
          [
            16,
            1,
            1
          ],
          [
            0,
            0,
            1
          ],
          [
            14,
            1,
            1
          ],
          [
            0,
            1,
            1
          ],
          [
            0,
            0,
            0
          ],
          [
            11,
            1,
            1
          ],
          [
            2,
            0,
            0
          ],
          [
            0,
            0,
            0
          ],
          [
            0,
            0,
            0
          ],
          [
            0,
            1,
            1
          ],
          [
            0,
            1,
            1
          ]
        ]
      ]
    }
  },
  "catalogue": [
    {
      "k": 0,
      "oldest_prefix": [
        11,
        9
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            11,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 4,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwoOnePredecessorExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwoOnePredecessorExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 1,
      "oldest_prefix": [
        5,
        4
      ],
      "extra": [
        {
          "grow": 0,
          "prefix": [
            5,
            4
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 6,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TenNinePredecessorExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TenNinePredecessorExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 2,
      "oldest_prefix": [
        18,
        0
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            18,
            0
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 7,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:BeyondTenNineExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:BeyondTenNineExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 3,
      "oldest_prefix": [
        18,
        9
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            18,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 7,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:BeyondTenNineExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:BeyondTenNineExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 4,
      "oldest_prefix": [
        13,
        5
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            13,
            5
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 8,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyOneRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyOneRowExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 5,
      "oldest_prefix": [
        13,
        14
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            13,
            14
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 8,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyOneRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyOneRowExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 6,
      "oldest_prefix": [
        11,
        2
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            11,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 9,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 7,
      "oldest_prefix": [
        11,
        11
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            11,
            11
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 9,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 8,
      "oldest_prefix": [
        1,
        3
      ],
      "extra": [
        {
          "grow": 0,
          "prefix": [
            1,
            3
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 9,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 9,
      "oldest_prefix": [
        11,
        5
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            11,
            5
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 9,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 10,
      "oldest_prefix": [
        11,
        14
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            11,
            14
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            7
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            14
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 9,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyTwoRowExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 11,
      "oldest_prefix": [
        10,
        1
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            10,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 10,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyThreeRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyThreeRowExtension",
          "root_case": 5
        }
      ]
    },
    {
      "k": 12,
      "oldest_prefix": [
        10,
        10
      ],
      "extra": [
        {
          "grow": 1,
          "prefix": [
            10,
            10
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            4
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            9,
            9
          ]
        },
        {
          "grow": 1,
          "prefix": [
            10,
            9
          ]
        },
        {
          "grow": 0,
          "prefix": [
            1,
            0
          ]
        },
        {
          "grow": 0,
          "prefix": [
            2,
            1
          ]
        },
        {
          "grow": 0,
          "prefix": [
            4,
            2
          ]
        },
        {
          "grow": 0,
          "prefix": [
            8,
            5
          ]
        }
      ],
      "length": 10,
      "origins": [
        {
          "case": 1,
          "storekey": "M4Next:TwentyThreeRowExtension",
          "root_case": 1
        },
        {
          "case": 5,
          "storekey": "M4Next:TwentyThreeRowExtension",
          "root_case": 5
        }
      ]
    }
  ],
  "classifier_targets": [
    [
      16,
      10
    ],
    [
      8,
      5
    ],
    [
      4,
      2
    ],
    [
      2,
      1
    ],
    [
      1,
      0
    ],
    [
      10,
      9
    ],
    [
      9,
      9
    ],
    [
      4,
      9
    ],
    [
      4,
      14
    ],
    [
      2,
      4
    ],
    [
      2,
      7
    ],
    [
      1,
      2
    ]
  ],
  "classifier_choices": [
    [
      {
        "grow": 0,
        "prefix": [
          8,
          5
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          4,
          2
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          2,
          1
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          1,
          0
        ]
      },
      {
        "grow": 1,
        "prefix": [
          11,
          9
        ]
      }
    ],
    [
      {
        "grow": 1,
        "prefix": [
          10,
          9
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          5,
          4
        ]
      },
      {
        "grow": 1,
        "prefix": [
          9,
          9
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          4,
          9
        ]
      },
      {
        "grow": 0,
        "prefix": [
          4,
          14
        ]
      },
      {
        "grow": 1,
        "prefix": [
          18,
          0
        ]
      },
      {
        "grow": 1,
        "prefix": [
          18,
          9
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          2,
          4
        ]
      },
      {
        "grow": 1,
        "prefix": [
          13,
          5
        ]
      },
      {
        "grow": 1,
        "prefix": [
          13,
          14
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          2,
          7
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          1,
          2
        ]
      },
      {
        "grow": 1,
        "prefix": [
          11,
          2
        ]
      },
      {
        "grow": 1,
        "prefix": [
          11,
          11
        ]
      }
    ],
    [
      {
        "grow": 0,
        "prefix": [
          1,
          3
        ]
      },
      {
        "grow": 1,
        "prefix": [
          11,
          5
        ]
      },
      {
        "grow": 1,
        "prefix": [
          11,
          14
        ]
      }
    ],
    [
      {
        "grow": 1,
        "prefix": [
          10,
          1
        ]
      },
      {
        "grow": 1,
        "prefix": [
          10,
          10
        ]
      }
    ]
  ],
  "source_store_locators": {
    "M4Physical:Source": {
      "blob": "80b9b97ad6e4765f86c5d5605f2adf9e52fcf658",
      "sha256": "c33b447963864ff95b13bdf42e2812eb9f5f19c975781b3b04b3a89718a9e965",
      "bytes": 11887,
      "mode": 292
    },
    "M4Physical:FiniteClock": {
      "blob": "645821939f4502caa3e745eae9023e9305ac4385",
      "sha256": "ff3d0827b6e0811e4692b3f50c9ebc51f98f3f156e6fe2016ca8d2f3ab9a87d5",
      "bytes": 84595,
      "mode": 292
    },
    "M4Physical:Tagged": {
      "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
      "sha256": "69064f89170502a0e8a856fbeceab4c0fe7af315f10c6290622436bd6ea0ae4f",
      "bytes": 76077,
      "mode": 292
    },
    "M4Physical:EarlierGrowth": {
      "blob": "cf70665f767df1773d8a44469924d3dfe3f4e2c8",
      "sha256": "5126bcbd26c44bf3849f487fe31df8469b6d34de939740313377fb87fc94b527",
      "bytes": 16559,
      "mode": 292
    },
    "M4Physical:TagTwoTenth": {
      "blob": "6be19c3b3a51486ec261df70861b2d44c02fb98b",
      "sha256": "c414485968092d05559f6ffd8496c1045a4dbabbac4d0f568a09bd840444b755",
      "bytes": 8182,
      "mode": 292
    },
    "M4Physical:Selector": {
      "blob": "71c6e999e146ea7cd778e33a8cfa60a9e27a065f",
      "sha256": "da1aa60443740381ea5b78a3a6e10419c7681b917c394a537b6e1da26fdd9f82",
      "bytes": 17075,
      "mode": 292
    },
    "M4Physical:ThreeEleven": {
      "blob": "c0b5043a1d1a264b0a295c36546b3297b1d5503f",
      "sha256": "e37b2800f02a16076ef14ac8ee13cfec6b21133246808bf21bb6ae3925990a9c",
      "bytes": 12610,
      "mode": 292
    },
    "M4Actual:EarlierInverse": {
      "blob": "0e6940925d04ed18948f7160d24cac93754ea4ca",
      "sha256": "f60800f98e4a61bcae518796be93d9b3c0ddd39626f1bd9d1d9acd751efdd352",
      "bytes": 25357,
      "mode": 292
    },
    "Onset14:FoundationSource": {
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
      "bytes": 218799,
      "mode": 292
    },
    "M4Actual:AliasesSource": {
      "blob": "89b7a058fe37ead5a25ef9b955d0065a8392ba04",
      "sha256": "cde85acca064b5caa4df853fb24d4ddc1eb949402135fbf2e6ae4abac36ca28b",
      "bytes": 37361,
      "mode": 292
    },
    "SmallPairs:Source": {
      "blob": "0055bb49db8436ecab50b9efe6825439a12dcb39",
      "sha256": "5e41d042f3e0679d099a9e787fb395c017fba892d272d509471bb410bc0c496c",
      "bytes": 11576,
      "mode": 292
    },
    "M4Physical:FiniteInterface": {
      "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2",
      "sha256": "6b5f75f2dbcdd0fab3bec1fee53cbd55cf598839a49356a9daa2303ac18a69f2",
      "bytes": 2962,
      "mode": 292
    },
    "Shorter:FiniteSource": {
      "blob": "d1824c8682be9075000c360139e6a9971283a911",
      "sha256": "f2a6ce377e2458317cf84d2ab663224ff81977641c98d0f3307a7df63a46dee0",
      "bytes": 149111,
      "mode": 292
    },
    "M4Combined:TenClock": {
      "blob": "03c042ec9561f78b7723307ddc27fc807fbc695f",
      "sha256": "6231e432611366cef5594ef73c1108374586c1bee1ad293a99bfd70340f28b0d",
      "bytes": 24807,
      "mode": 292
    },
    "ShortActual:ForwardPrefix": {
      "blob": "184ab69243849aff1ccc1cf83d5f2e69abb19f5d",
      "sha256": "8bcda9bd08518591b79c05323dac515eed865c9fded8334851c2eedf855d8271",
      "bytes": 5027,
      "mode": 292
    },
    "ShortActual:ActualPrefix": {
      "blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
      "sha256": "12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",
      "bytes": 12661,
      "mode": 292
    },
    "Shorter:CanonicalBridge": {
      "blob": "0d9ed78cb9e12252b4e6564e61e362d4a36b5f81",
      "sha256": "67810ebba4444aaa82bfe4824fe761ab39bcbecc2586c7f31cfe045c99810ea8",
      "bytes": 7688,
      "mode": 292
    },
    "W3Route:Forward": {
      "blob": "81b4aa1677282a13aea40acec8a3209b0664ba31",
      "sha256": "b999af4fce6bebefbc517522d2d6489c43b74626fef3ba6bdb388e6e39a83453",
      "bytes": 8542,
      "mode": 292
    },
    "W3Route:PrefixCertificate": {
      "blob": "ad2f0d745b82ac796e7008894254f753ee396817",
      "sha256": "2b125b95c61604da41821eee4e58ce9a50f4039a7e43117a42194e6560adfca9",
      "bytes": 7753,
      "mode": 292
    },
    "ShortActual:CatalogueSource": {
      "blob": "d4d532009f9ccfc6a48dc00c82c849af3c785738",
      "sha256": "6b89da1b1249f3d2badb1dbdcba58205742d31960e997aeff43d736958f3fe7d",
      "bytes": 51728,
      "mode": 292
    },
    "OtherShort:Source": {
      "blob": "bc7571da754d90707b47cf2fe33ec03d75b0b1a0",
      "sha256": "91dc215beb95e1286bb40df131740dd7188dd9983759953449626535393283b6",
      "bytes": 17952,
      "mode": 292
    },
    "ShortActual:MainSource": {
      "blob": "f3003463f6f1cea60df0c438329863ed4b27c051",
      "sha256": "a2505370fa6f3c3de995f649b5b21163127f12efcddc2bdecd67186bf45dcfc8",
      "bytes": 41391,
      "mode": 292
    }
  },
  "prior_data_authorities": {
    "original_finite": {
      "blob": "645821939f4502caa3e745eae9023e9305ac4385",
      "sha256": "ff3d0827b6e0811e4692b3f50c9ebc51f98f3f156e6fe2016ca8d2f3ab9a87d5",
      "bytes": 84595,
      "mode": 292
    },
    "conditional_data": {
      "blob": "4cc7177bcea5e333dfd81f8afe64d45f9398f221",
      "sha256": "0fe15e04fbc6f30040897624aeef819108e1bfb3c1596db343973076560a80bb",
      "bytes": 722920,
      "mode": 292
    },
    "selector_package": {
      "blob": "674d87f51fad82f546425f4ac9a1d77143175464",
      "sha256": "31edf0118451899cc24ebfa144de8ce99b38cae0d835525629fa2fee296965fc",
      "bytes": 139101,
      "mode": 292
    }
  },
  "accepted_metadata_reused": {
    "blob": "41f486571bc01162ae0bc91e044fa1387282fc97",
    "sha256": "ebbac0d3a4f7542abb37248d28531f1dc67a7edbf0adc148624bc6f4d6507338",
    "bytes": 300724,
    "mode": 292
  },
  "execution": false
}
