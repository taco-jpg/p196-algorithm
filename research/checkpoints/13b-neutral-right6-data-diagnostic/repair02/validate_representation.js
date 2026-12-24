function validateRightSixRepresentation(original,repaired,sha256){
"use strict";
const must=(x,m)=>{if(!x)throw Error(m);};
const anchor="def roots : List (List Nat) := ",a=original.indexOf(anchor),end=original.indexOf("\n]\n\ntheorem roots_generated",a)+2;
must(a>=0&&end>a,"Original boundaries");
const literal=original.slice(a+anchor.length,end),oldRows=JSON.parse(literal);
must(Array.isArray(oldRows)&&oldRows.length===15610&&oldRows.every(r=>Array.isArray(r)&&r.length===6&&r.every(x=>Number.isInteger(x)&&x>=0&&x<=18)),"Exact original15610 six-Nat rows");
const suffix=original.slice(end),prefix=original.slice(0,a);
must(repaired.startsWith(prefix)&&repaired.endsWith(suffix),"Exact unchanged header and public API proof suffix");
const defs=[...repaired.matchAll(/private def (rootBlock[0-9]{3}) : List \(List Nat\) := (\[\n(?:  \[[0-9,]+\],?\n)+\])/g)];
must(defs.length===488,"All488 literal block declarations");
const blocks=new Map(),lexemes=new Map();
for(const m of defs){
 must(!blocks.has(m[1]),"Unique private block");
 const rows=JSON.parse(m[2]);must(rows.length>0&&rows.length<=32,"Shallow32-row blocks");
 const text=m[2].split("\n").slice(1,-1).map(x=>x.slice(2).replace(/,$/,""));
 must(text.length===rows.length&&text.every((x,i)=>JSON.stringify(JSON.parse(x))===JSON.stringify(rows[i])),"Block lexical data");
 blocks.set(m[1],rows);lexemes.set(m[1],text);
}
const at=repaired.indexOf("def roots : List (List Nat) :=\n"),proofStart=repaired.indexOf("\n\ntheorem roots_generated",at);
must(at>=0&&proofStart>at,"Unique repaired public declaration");
const expr=repaired.slice(at+"def roots : List (List Nat) :=\n".length,proofStart).trim();
const tokens=expr.match(/rootBlock[0-9]{3}|\+\+|[()]/g)||[];
must(tokens.join("")===expr.replace(/\s/g,""),"Only balanced append and private constants");
let p=0;
function parse(){
 const token=tokens[p++];
 if(token==="("){const l=parse();must(tokens[p++]==="++","Binary append");const r=parse();must(tokens[p++]===")","Balanced parentheses");return{names:l.names.concat(r.names),depth:1+Math.max(l.depth,r.depth)};}
 must(blocks.has(token),"Named data leaf");return{names:[token],depth:0};
}
const tree=parse();must(p===tokens.length,"Complete expression");
must(tree.names.length===488&&new Set(tree.names).size===488,"Every block exactly once");
must(tree.names.every((s,i)=>s==="rootBlock"+String(i).padStart(3,"0")),"Original block order");
const flat=tree.names.flatMap(n=>blocks.get(n)),text=tree.names.flatMap(n=>lexemes.get(n));
must(flat.length===15610,"Exact flattened row count");
must(JSON.stringify(flat)===JSON.stringify(oldRows),"Every flattened element and row order match");
const flatLiteral="[\n"+text.map((s,i)=>"  "+s+(i+1<text.length?",":"")).join("\n")+"\n]";
must(flatLiteral===literal,"Flattened literal byte-for-byte identity");
must(tree.depth===9,"Balanced append depth9");
const directNames=[...repaired.matchAll(/^def ([_A-Za-z0-9]+)\b/gm)].map(x=>x[1]);
const oldNames=[...original.matchAll(/^def ([_A-Za-z0-9]+)\b/gm)].map(x=>x[1]);
must(JSON.stringify(directNames)===JSON.stringify(oldNames),"Public definitions retained");
const options=s=>s.split("\n").filter(x=>/^set_option /.test(x));
must(JSON.stringify(options(original))===JSON.stringify(options(repaired)),"All existing options unchanged");
return{status:"PASS_EXACT_LITERAL_REPRESENTATION_AND_API_COMPARISON",original_sha256:sha256(original),repaired_sha256:sha256(repaired),
 original_literal_sha256:sha256(literal),flattened_literal_sha256:sha256(flatLiteral),literal_bytes:literal.length,
 original_rows_json_sha256:sha256(JSON.stringify(oldRows)),flattened_rows_json_sha256:sha256(JSON.stringify(flat)),
 row_count:flat.length,row_width:6,literal_blocks:blocks.size,block_sizes:[...blocks.values()].map(x=>x.length),
 balanced_append_depth:tree.depth,private_constants_only:true,public_definitions:directNames,
 header_sha256:sha256(prefix),public_theorem_suffix_sha256:sha256(suffix),header_and_suffix_byte_identical:true,
 unchanged_options:options(original),original_candidate_generator_executions:0,transition_queries:0,
 original_search_repeats:0,journal_reconstruction:false,compiler_runs:0,official_replays:0,
 proof_status:"UNCOMPILED; unchanged roots_generated kernel decision and roots_partition rfl remain obligations"};
}