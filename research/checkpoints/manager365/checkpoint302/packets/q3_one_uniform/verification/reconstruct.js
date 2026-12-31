function declaration(s,kind,name){const re=new RegExp("(^|\\n)(?:(?:private|protected) )?"+kind+" "+name+"(?=[\\s{(:])","g");const m=re.exec(s);if(!m)throw Error(kind+" "+name);const a=m.index+(m[1]||"").length;const rest=s.slice(a+m[0].length-(m[1]||"").length);const next=/\n(?=(?:(?:private|protected) )?(?:theorem |def |structure |namespace |end |set_option |abbrev |lemma )|#print |\/--|\/-!)/.exec(rest);return s.slice(a,next?a+m[0].length-(m[1]||"").length+next.index:s.length).trim();}
function splitSignature(dec){const m=/^(?:(?:private|protected) )?(def|theorem|structure) ([A-Za-z0-9_'.]+)\s*/.exec(dec);if(!m)throw Error("declaration start");let rest=dec.slice(m[0].length),depth=0,colon=-1;for(let i=0;i<rest.length;i++){if("({[".includes(rest[i]))depth++;if(")}]".includes(rest[i]))depth--;if(rest[i]===":"&&depth===0&&rest[i+1]!=="="){colon=i;break;}}if(colon<0)throw Error("return colon "+m[2]);const binders=rest.slice(0,colon).trim();const args=[];let i=0;while(i<binders.length){if(!"({[".includes(binders[i])){i++;continue;}let a=i,dep=1;i++;while(i<binders.length&&dep){if("({[".includes(binders[i]))dep++;if(")}]".includes(binders[i]))dep--;i++;}const group=binders.slice(a+1,i-1),c=group.indexOf(":");if(c<0)throw Error("untyped "+group);args.push(...group.slice(0,c).trim().split(/\s+/));}const tail=rest.slice(colon+1).trim();let eq=-1,lev=0;for(let j=0;j<tail.length-1;j++){if("({[".includes(tail[j]))lev++;if(")}]".includes(tail[j]))lev--;if(tail[j]===":"&&tail[j+1]==="="&&lev===0){eq=j;break;}}return{kind:m[1],short:m[2],binders,args,arity:args.length,type:eq<0?tail.split(/\n  \|/)[0].trim():tail.slice(0,eq).trim(),body:eq<0?null:tail.slice(eq+2).trim(),declaration:dec};}
function prepareTileChecks(records, owners) {
  const get = path => { const r=records.find(x=>x.path===path); if(!r)throw Error("missing "+path); return r.body; };
  const source=get("P196/Direct196Nongrowth/TwoEntryElevenBlockPhysicalFamily.lean");
  const api=JSON.parse(get("API.json")), spans=JSON.parse(get("OWNER_SPANS.json"));
  const publicRows=api.public.map(r=>{
    const short=r.name.split(".").at(-1);
    return {...splitSignature(declaration(source,r.kind,short)),name:r.name};
  });
  const importedRows=spans.spans.map(r=>r.kind==="recursive_def"?
    {...r,short:r.name.split(".").at(-1),body:null,declaration:r.full_literal_span}:
    {...splitSignature(r.full_literal_span),name:r.name,source:r.source,namespace:r.namespace});
  return {
    source, sourceIdentity:api.selected.source,
    publicAudit:get("audits/PUBLIC_FULL_50_61.lean"),
    importedAudit:get("audits/IMPORTED_EXACT_FULL_67_325.lean"),
    combinedAudit:get("audits/COMBINED_EXACT_FULL_117_386.lean"),
    publicRows,importedRows,
    importedExamples:importedRows.map(r=>({name:r.name,definition_body_checks:r.kind==="recursive_def"?2:r.kind==="def"?1:0})),
    owners,fixedSource:get("references/FixedWholeWordControl.lean"),
    layout:api.audit_rendering,counts:api.counts
  };
}
// Supply each whole owner body from its immutable source identity in OWNER_SPANS.json.
// The runner hashes every supplied owner body before accepting its literal spans.
// const input = prepareTileChecks(complete.records, immutableOwnerBodies);
// const result = runTileChecks(input, checksumHelper.ident);
