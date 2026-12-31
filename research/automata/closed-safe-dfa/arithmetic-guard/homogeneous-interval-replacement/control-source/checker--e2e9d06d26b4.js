function verifyReplacementPacket(p,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const ws=s=>String(s).replace(/\s+/g," ").trim();
 const {source:s,driver:d,api:a,parsed:rawParsed,oldSource,base,closure:c,contracts:k,inverse:v}=p;
 const parsed=rawParsed.map(x=>{if(x.name!=="actual_deletion_closed")return x;const body=x.full_declaration.indexOf(" := by");const head=x.full_declaration.slice(0,body);const colon=head.indexOf(" :\n    let w");if(body<0||colon<0)throw Error("Let-result header boundary");const binders=head.slice(("theorem "+x.name).length,colon).trim();const result=head.slice(colon+2).trim();return {...x,full_type:"∀ "+binders+",\n"+result};});
 ck("whole source identity",pin(H.textPin(s),a.subject.source)&&s===a.subject.source_text);
 ck("whole driver identity",pin(H.textPin(d),a.driver.source)&&d===a.driver.source_text);
 ck("20 whole source declarations",parsed.length===20&&a.declarations.length===20);
 ck("15 complete public types",parsed.filter(x=>x.visibility==="public").length===15&&a.public_types.length===15);
 ck("no source proof holes or evaluations",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|#eval)\b/m.test(s));
 ck("no driver proof holes or evaluations",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|#eval)\b/m.test(d));
 for(const x of a.declarations){
  const own=parsed.find(z=>z.name===x.name);
  ck("source exact declaration extent "+x.name,s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  ck("source declaration hash "+x.name,pin(H.textPin(x.full_declaration),x.declaration_identity));
  ck("source header hash "+x.name,pin(H.textPin(x.full_header),x.header_identity));
  ck("independent complete type "+x.name,!!own&&ws(own.full_type)===ws(x.full_type)&&own.visibility===x.visibility&&own.kind===x.kind);
 }
 const examples=[...d.matchAll(/^example\s*:\s*([\s\S]*?)\s*:=\s*@([A-Za-z0-9_.']+)/gm)].map(x=>({type:x[1],name:x[2]}));
 ck("15 exact imported examples",examples.length===15);
 for(const t of a.public_types){
  const ex=examples.find(x=>x.name===t.qualified_name),own=parsed.find(x=>x.qualified_name===t.qualified_name);
  ck("complete imported type "+t.name,!!ex&&!!own&&ws(ex.type)===ws(own.full_type)&&ws(t.full_type)===ws(own.full_type));
 }
 const sa=[...s.matchAll(/^#print axioms ([A-Za-z0-9_.']+)$/gm)].map(x=>a.subject.module+"."+x[1]);
 const da=[...d.matchAll(/^#print axioms ([A-Za-z0-9_.']+)$/gm)].map(x=>x[1]);
 ck("13 ordered source/imported audits",sa.length===13&&JSON.stringify(sa)===JSON.stringify(da));
 ck("all public theorems audited",parsed.filter(x=>x.visibility==="public"&&x.kind==="theorem").every(x=>sa.includes(x.qualified_name)));
 const nodes=[...base.nodes,...c.additional_nodes],by=new Map(nodes.map(n=>[n.module,n]));
 ck("complete22 module closure",nodes.length===22&&by.size===22&&c.order.length===22&&c.missing.length===0);
 for(const n of nodes){ck("whole source pin "+n.module,pin(H.textPin(n.source_text),n.source));}
 for(const n of c.inherited_nodes){const b=by.get(n.module);ck("same inherited source "+n.module,pin(n.source,b?.source)&&((!n.object&&!b?.object)||pin(n.object,b?.object)));}
 for(const n of nodes){const imports=[...n.source_text.matchAll(/^import ([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);for(const im of imports)ck("import owner "+n.module+" -> "+im,im==="Std"||by.has(im));}
 ck("47 direct original contracts",k.contracts.length===47);
 for(const x of k.contracts){
  const n=by.get(x.module);
  ck("contract source owner "+x.qualified_name,!!n&&pin(x.source,n.source));
  ck("contract full exact extent "+x.qualified_name,!!n&&n.source_text.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  ck("contract declaration hash "+x.qualified_name,pin(H.textPin(x.full_declaration),x.declaration_identity));
  ck("contract header hash "+x.qualified_name,pin(H.textPin(x.full_header),x.header_identity));
 }
 ck("before source identity",pin(H.textPin(oldSource),v.before));
 ck("after source identity",pin(H.textPin(s),v.after));
 let forward=oldSource;
 for(const o of v.operations){
  ck("forward splice old literal "+o.before_start_utf16,forward.slice(o.before_start_utf16,o.before_start_utf16+o.before.length)===o.before);
  forward=forward.slice(0,o.before_start_utf16)+o.after+forward.slice(o.before_start_utf16+o.before.length);
 }
 ck("whole forward inverse",forward===s);
 let reverse=s;
 for(const o of [...v.operations].reverse()){
  ck("reverse splice new literal "+o.after_start_utf16,reverse.slice(o.after_start_utf16,o.after_start_utf16+o.after.length)===o.after);
  reverse=reverse.slice(0,o.after_start_utf16)+o.before+reverse.slice(o.after_start_utf16+o.after.length);
 }
 ck("whole reverse inverse",reverse===oldSource);
 ck("original16 proof prefix unchanged",s.slice(0,v.operations[0].before_start_utf16)===oldSource.slice(0,v.operations[0].before_start_utf16));
 ck("N+2 actual reserve retained",a.public_types.find(x=>x.name==="actual_constant_replacement").full_type.includes("a + (N + 2) ≤ L / 2"));
 ck("strict literal deletion",a.public_types.find(x=>x.name==="actual_constant_deletion").full_type.includes(".pairs.length < L / 2"));
 return {schema:"P196_ROOT_HOMOGENEOUS_REPLACEMENT_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_execution:0,provider_execution:0,native_result:false};
}
