function(input,pin){
const checks=[],ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
const eq=(a,b)=>["blob","sha256","bytes"].every(k=>a[k]===b[k]);
const {source,delta,intake}=input,block=delta.blocks[0];
ck("one insertion block",delta.blocks.length===1&&block.kind==="insert"&&block.before==="");
ck("current source triple pin",eq(pin(source),intake.source));
ck("exact inserted bytes",source.slice(block.character_offset,block.character_offset+block.after.length)===block.after);
const original=source.slice(0,block.character_offset)+source.slice(block.character_offset+block.after.length);
ck("original source reconstructed with exact triple pin",eq(pin(original),intake.original));
ck("forward whole source",original.slice(0,block.character_offset)+block.after+original.slice(block.character_offset)===source);
ck("insertion byte offset",pin(original.slice(0,block.character_offset)).bytes===block.byte_offset);
ck("byte increase367",pin(source).bytes-pin(original).bytes===367);
const names=["fit_one","fit_two","fit_three","headCells","physical_initials","tailSpecs","tailRows","tail_chain"];
for(const name of names){
const a=intake.aliases.find(x=>x.old===name);
ck(name+" original span",!!a&&original.slice(a.original_full_span.start,a.original_full_span.end)===a.original_full_span.text);
ck(name+" current unchanged span",!!a&&source.slice(a.original_full_span.start,a.original_full_span.end)===a.original_full_span.text);
ck(name+" public reducible alias exactly once",source.split("abbrev "+name+"_api := @"+name+"\n").length===2);
ck(name+" alias reported span",!!a&&source.slice(a.alias_full_span.start,a.alias_full_span.end)===a.alias_full_span.text);
}
const declarations=[...original.matchAll(/^(?:private )?(?:theorem|def|structure|abbrev)\s+(\w+)/gm)];
ck("21 original declarations",declarations.length===21);
ck("29 current declarations",[...source.matchAll(/^(?:private )?(?:theorem|def|structure|abbrev)\s+(\w+)/gm)].length===29);
for(let i=0;i<declarations.length;i++){const start=declarations[i].index,end=i+1<declarations.length?declarations[i+1].index:original.indexOf("\n#print",start);const actualEnd=end<0?block.character_offset:end;ck("unchanged declaration "+declarations[i][1],original.slice(start,actualEnd)===source.slice(start,actualEnd));}
for(const [name,re] of [["imports",/^import .+$/gm],["options",/^set_option .+$/gm],["axiom prints",/^#print axioms .+$/gm]]) ck(name+" unchanged",JSON.stringify(original.match(re))===JSON.stringify(source.match(re)));
ck("no proof escape tokens",!/\b(?:sorry|admit|axiom|unsafe)\b|native_decide/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
ck("base independent review exact source",eq(input.baseReview.current_source,intake.original)&&input.baseReview.findings.length===0);
return {schema:"p196-fourteen-alias-root-data-v1",source:pin(source),original:pin(original),checks,passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass)};
}
