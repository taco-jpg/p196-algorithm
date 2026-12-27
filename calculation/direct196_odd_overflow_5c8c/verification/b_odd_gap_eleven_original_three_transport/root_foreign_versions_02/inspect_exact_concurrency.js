function inspectExactWorkflowConcurrency(source,ownedGroups){
 const lines=source.split("\n"),structure=[],blocks=[],flags=[];let block=null;
 for(let i=0;i<lines.length;i++){
  const line=lines[i],trim=line.trim(),indent=(line.match(/^ */)||[""])[0].length;
  if(block&&trim&&indent<=block.indent)block=null;
  const inBlock=block!==null;
  if(!inBlock&&trim&&!trim.startsWith("#")){
   if(/^\s*\t/.test(line))throw Error("tab indentation");
   structure.push({line:i+1,indent,text:line});
   const m=line.match(/^\s*(?:-\s+)?([A-Za-z0-9_-]+):\s*([|>])[-+0-9]*\s*(?:#.*)?$/);
   if(m){block={line:i+1,indent,key:m[1]};blocks.push(block);}
  }
  for(let j=0;j<line.length;j++)if(line[j]==="*"||line[j]==="&")flags.push({line:i+1,column:j+1,character:line[j],scope:inBlock?"block scalar":trim.startsWith("#")?"comment":"YAML scalar or expression",block_header:inBlock?block.line:null,text:line});
 }
 const concurrency=structure.filter(x=>/^\s*concurrency\s*:/.test(x.text)),groups=structure.filter(x=>/^\s*group\s*:/.test(x.text));
 if(concurrency.length!==1||concurrency[0].indent!==0||concurrency[0].text!=="concurrency:")throw Error("nonstandard concurrency structure");
 const group=structure.find(x=>x.line>concurrency[0].line&&x.indent===2&&/^  group: /.test(x.text));
 if(!group||groups.length!==1)throw Error("group mapping");
 const literal=group.text.slice("  group: ".length);
 const symbolic=literal.match(/^([A-Za-z0-9_-]+)-\$\{\{ github\.ref \}\}$/); if(!/^[A-Za-z0-9_-]+$/.test(literal)&&!symbolic)throw Error("unsupported group expression");
 const cancel=structure.find(x=>x.line>group.line&&x.indent===2&&/^  cancel-in-progress:/.test(x.text));
 if(!cancel||cancel.text!=="  cancel-in-progress: false")throw Error("cancellation value");
 const yamlAliases=structure.filter(x=>/(?:^|[\s\[{,])(?:[&*][A-Za-z0-9_-]+)|^\s*<<\s*:/.test(x.text));
 if(yamlAliases.length)throw Error("structural anchor/alias/merge");
 const jobUses=structure.filter(x=>x.indent===4&&/^    uses\s*:/.test(x.text));if(jobUses.length)throw Error("reusable workflow delegation");
 const fixedPrefix=symbolic?symbolic[1]+"-":null; const collision=ownedGroups.filter(x=>symbolic?x.toLowerCase().startsWith(fixedPrefix.toLowerCase()):x.toLowerCase()===literal.toLowerCase());
 return{group_kind:symbolic?"FIXED_PREFIX_PLUS_GITHUB_REF":"LITERAL",group_expression:literal,fixed_prefix:fixedPrefix,universal_prefix_exclusion:symbolic?collision.length===0:null,literal_group:symbolic?null:literal,top_level_concurrency_line:concurrency[0].line,group_line:group.line,cancel_in_progress:false,job_level_concurrency_keys:0,reusable_job_uses:0,structural_aliases_or_merges:0,owned_groups:ownedGroups,case_folded_collisions:collision,structural_blocks:blocks,flags,raw_star_count:flags.filter(x=>x.character==="*").length,raw_ampersand_count:flags.filter(x=>x.character==="&").length,scope:"Exact whole-source concurrency disposition only; generic conservative raw-character flags are preserved. No run, active-set, artifact, resource admission or execution result is inferred."};
}
