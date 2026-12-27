function reviewProviderUnion(H,api,map,sources,classification) {
  const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(label,passed,detail)=>checks.push({label,passed:!!passed,...(detail===undefined?{}:{detail})});
  const records=["own","direct","literal","chain"].flatMap(k=>api[k]);
  const pinEqual=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const uniqueSources=new Map(records.map(r=>[r.source.git_blob,r.source]));
  check("complete API counts",same([api.own.length,api.direct.length,api.literal.length,api.chain.length],[4,4,17,8]));
  check("twenty complete source identities",uniqueSources.size===20);
  for(const [sha,pin] of uniqueSources)check("full source "+sha,pinEqual(H.pin(sources[sha]),pin));
  for(const [i,r] of records.entries()){
    const bytes=H.utf8(sources[r.source.git_blob]),full=H.utf8(r.full);
    check("declaration full interval "+i,r.end_byte-r.start_byte===full.length&&full.every((v,j)=>bytes[r.start_byte+j]===v),r.namespace+"."+r.name);
    check("declaration type/body reconstruction "+i,r.full===r.type+r.separator+r.body);
    check("declaration three pins "+i,pinEqual(H.pin(r.full),r.full_pin)&&pinEqual(H.pin(r.type),r.type_pin)&&pinEqual(H.pin(r.body),r.body_pin));
    check("declaration namespace "+i,sources[r.source.git_blob].includes("namespace "+r.namespace));
  }
  const literals=new Map(api.literal.map(r=>[r.namespace+"."+r.name,r]));
  const tokenize=s=>{const out=[];let i=0;const re=/\s+|[()[\],]|\d+|\.?[A-Za-z_][A-Za-z0-9_.]*/y;while(i<s.length){re.lastIndex=i;const m=re.exec(s);if(!m)throw new Error("Unexpected literal token at "+i);if(!/^\s+$/.test(m[0]))out.push(m[0]);i=re.lastIndex;}return out;};
  function parseTree(body){
    const ts=tokenize(body);let i=0;
    const expect=t=>{if(ts[i++]!==t)throw new Error("tree expected "+t);};
    const row=()=>{expect("[");const r=[];if(ts[i]!=="]"){for(;;){if(!/^\d+$/.test(ts[i]))throw new Error("non-natural row");r.push(Number(ts[i++]));if(ts[i]!==",")break;i++;}}expect("]");return r;};
    const walk=()=>{if(ts[i]==="("){i++;const r=walk();expect(")");return r;}if(ts[i]===".empty"){i++;return [];}expect(".node");const left=walk(),v=row(),right=walk();return [...left,v,...right];};
    const rows=walk();if(i!==ts.length)throw new Error("unconsumed tree tokens");return rows;
  }
  const treeRows=new Map(),leafOccurrences=[];
  for(const l of map.earlier_leaves){
    const r=literals.get(l.namespace+"."+l.declaration);if(!r)throw new Error("missing leaf");
    const rows=parseTree(r.body);treeRows.set(l.namespace+"."+l.declaration,rows);
    check("literal leaf "+l.leaf_order,same(rows.map((row,leaf_ordinal)=>({leaf_ordinal,row})),l.rows)&&rows.length===l.count&&rows.every(x=>x.length===7&&x.every(Number.isSafeInteger)));
    check("literal leaf source/span "+l.leaf_order,pinEqual(r.source,l.source)&&pinEqual(r.full_pin,l.full_declaration)&&r.start_byte===l.body_span.start&&r.end_byte===l.body_span.end);
    rows.forEach((row,j)=>leafOccurrences.push({union_ordinal:leafOccurrences.length,group:"earlier",leaf_order:l.leaf_order,leaf_ordinal:j,module:l.module,declaration:l.declaration,source:l.source,row}));
  }
  const forestRecords=new Map(map.forest_join_declarations.map(r=>[r.namespace+"."+r.name,r])),expanded=new Map();
  const qualify=(id,ns)=>id.startsWith("W20ScalarT240.")?id:id.includes(".")?"W20ScalarT240."+id:ns+"."+id;
  function forest(name,stack=[]){
    if(expanded.has(name))return expanded.get(name);
    if(stack.includes(name))throw new Error("cyclic forest");
    const r=forestRecords.get(name);if(!r)throw new Error("missing forest "+name);
    const ts=tokenize(r.body);let i=0;
    const expect=t=>{if(ts[i++]!==t)throw new Error("forest expected "+t);};
    const walk=()=>{
      if(ts[i]==="("){i++;const v=walk();expect(")");return v;}
      if(ts[i]===".join"){i++;return [...walk(),...walk()];}
      if(ts[i]===".leaf"){i++;const n=qualify(ts[i++],r.namespace);if(!treeRows.has(n))throw new Error("unknown tree "+n);return treeRows.get(n);}
      const n=qualify(ts[i++],r.namespace);return forest(n,[...stack,name]);
    };
    const rows=walk();if(i!==ts.length)throw new Error("unconsumed forest tokens");expanded.set(name,rows);
    const old=literals.get(name);check("forest complete declaration "+name,!!old&&same(old,r));
    return rows;
  }
  const earlier=forest("W20ScalarT240.Terminal22Preimage171Earlier.oneTree45");
  check("complete earlier join order",same(earlier,leafOccurrences.map(x=>x.row))&&earlier.length===135&&expanded.size===5);
  const pending=api.literal.find(x=>x.name==="fullAt45"),fresh=api.literal.find(x=>x.name==="rows45");
  const pendingRows=JSON.parse(pending.body.trim()),freshRows=JSON.parse(fresh.body.trim());
  check("pending full literal93",pendingRows.length===93&&pendingRows.every(x=>Array.isArray(x)&&x.length===7&&x.every(Number.isSafeInteger)));
  check("fresh full literal84",freshRows.length===84&&freshRows.every(x=>Array.isArray(x)&&x.length===7&&x.every(Number.isSafeInteger)));
  const occurrences=[...leafOccurrences];
  for(const [group,r,rows] of [["pending_third",pending,pendingRows],["fresh84",fresh,freshRows]])rows.forEach((row,j)=>occurrences.push({union_ordinal:occurrences.length,group,group_ordinal:j,module:r.module,declaration:r.name,source:r.source,row}));
  check("complete occurrence count",occurrences.length===312&&map.total_occurrences===312&&map.row_occurrences.length===312);
  occurrences.forEach((x,i)=>check("source-to-occurrence "+i,same(x,map.row_occurrences[i])));
  const providerSet=new Set(occurrences.map(x=>JSON.stringify(x.row)));
  check("full provider unique count",providerSet.size===265);
  check("provider concatenation order",api.own[0].body.replace(/\s+/g,"")==="forestMembersTerminal22Preimage171Earlier.oneTree45++(Terminal22Selected16CodeOneThirdThrough45.fullAt45++Terminal22Selected16FreshResidual36Through45.rows45)");
  const member=api.literal.find(x=>x.name==="members"),fm=api.literal.find(x=>x.name==="forestMembers");
  check("tree members semantics",member.body.replace(/\s+/g,"")==="|.empty=>[]|.nodeleftvalueright=>membersleft++[value]++membersright");
  check("forest members semantics",fm.body.replace(/\s+/g,"")==="|.leaft=>memberst|.joinab=>forestMembersa++forestMembersb");
  const ownSource=sources[api.own[0].source.git_blob];
  check("no source proof holes",!/\b(?:sorry|admit|axiom)\b/.test(ownSource));
  check("exact source declarations",same([...ownSource.matchAll(/^(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),api.own.map(x=>x.name)));
  check("exact three axiom selectors",same([...ownSource.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),["mem_providerRows","caps_provider_rows_excluded","caps_finite_cover_excluded"]));
  const main=api.own.find(x=>x.name==="caps_provider_rows_excluded"),cover=api.own.find(x=>x.name==="caps_finite_cover_excluded");
  check("same-row direct endpoints only",main.body.includes("width rows hc b hb hw15 h27 h36 hearlier")&&main.body.includes("width rows hc b hb hw15 h27 h36 hthird")&&main.body.includes("width rows hc b hb (by omega) h53")&&main.body.includes("width rows hc b hb hw15 h27 h36 hfresh"));
  check("no hidden code or seed assumptions",!/\(code\b|\(hcode\b|\(hsrc\b|\(hseed\b|\(hinlet\b/.test(main.type));
  check("finite cover inclusion explicit",cover.type.includes("(hcover : entryRows.all (fun q => decide (q∈providerRows))=true)")&&cover.body.includes("of_decide_eq_true (List.all_eq_true.mp hcover _ hentry)"));
  const sorted=a=>[...a].sort((x,y)=>{for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;});
  const terminalRows=classification.rows.map(x=>x.row);
  check("classification full264 rows",terminalRows.length===264&&new Set(terminalRows.map(JSON.stringify)).size===264);
  const matched=sorted(terminalRows.filter(r=>providerSet.has(JSON.stringify(r)))),remaining=sorted(terminalRows.filter(r=>!providerSet.has(JSON.stringify(r))));
  check("classification matched177",matched.length===177&&same(matched,classification.matched45));
  check("classification remaining87",remaining.length===87&&same(remaining,classification.remaining45));
  return {schema:"p196-phase45-provider-union-root-review-v1",status:checks.every(x=>x.passed)?"SOURCE_AND_LITERAL_COMPARISON_PASS_NATIVE_PENDING":"REVIEW_FAILED",source:api.own[0].source,api_source_counts:{own:4,direct:4,literal:17,chain:8,complete_sources:20},literal_counts:{earlier:135,pending_third:93,fresh:84,occurrences:312,unique:265},checks,failed:checks.filter(x=>!x.passed),invocations:{physical:0,guard:0,native:0,original_query:0},qualification:"Independent complete source/literal comparison only. All imported native qualifications remain unchanged. No theorem is newly kernel-accepted by this review."};
}
