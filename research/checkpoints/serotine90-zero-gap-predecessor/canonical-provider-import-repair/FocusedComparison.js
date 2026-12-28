function checkImportDelta(input,U,D){
 const rows=[];const check=(name,pass)=>rows.push({name,pass:!!pass});
 const ident=(body,r)=>{const z=U.rawIdentity(U.utf8Encode(body));return z.computed_git_blob===(r.git_blob||r.computed_git_blob)&&z.sha256===r.sha256&&z.bytes===r.bytes;};
 check("exact_four_pairs",input.pairs.length===4);
 check("canonical_provider_identity",ident(input.provider.body,input.provider.record)&&input.provider.record.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("canonical_provider_module",input.provider.module==="P196.Foundations.LychrelDigitSums");
 for(const p of input.pairs){
  const pre=p.name+":";
  check(pre+"old_source_identity",ident(p.old_body,p.old_source));
  check(pre+"new_source_identity",ident(p.new_body,p.new_source));
  check(pre+"unchanged_audit_identity",ident(p.audit_body,p.audit));
  check(pre+"exact_original_line",p.span.start===0&&p.span.from==="import P196.Direct196Nongrowth.Foundation\n"&&p.old_body.startsWith(p.span.from)&&p.old_body.indexOf(p.span.from,1)<0);
  check(pre+"canonical_successor_line",p.span.to==="import P196.Foundations.LychrelDigitSums\n"&&p.new_body.startsWith(p.span.to));
  check(pre+"literal_forward_and_inverse",p.span.to+p.old_body.slice(p.span.from.length)===p.new_body&&p.span.from+p.new_body.slice(p.span.to.length)===p.old_body);
  check(pre+"all_remaining_bytes_identical",p.old_body.slice(p.span.from.length)===p.new_body.slice(p.span.to.length));
  const names=Array.from(p.old_body.matchAll(/^theorem (\w+)/gm)).map(x=>x[1]),newNames=Array.from(p.new_body.matchAll(/^theorem (\w+)/gm)).map(x=>x[1]);
  check(pre+"public_names_unchanged",names.length>0&&JSON.stringify(names)===JSON.stringify(newNames));
  check(pre+"full_public_types_and_proofs_unchanged",names.every(n=>{const a=D(p.old_body,n),b=D(p.new_body,n);return a.type===b.type&&a.proof===b.proof&&JSON.stringify(a.args)===JSON.stringify(b.args);}));
 }
 return {status:rows.every(x=>x.pass)?"PASS_FOCUSED_SOURCE_DELTA_ONLY":"FAIL",invocations:1,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,native_calls:0,whole_source_replays:0};
}
