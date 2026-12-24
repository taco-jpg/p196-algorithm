// Structural/API audit of emitted CodeTree sources; no compiler or graph search.
import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
const sha=b=>createHash("sha256").update(b).digest("hex");
const git=b=>createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex");
const directory=process.argv[2],output=process.argv[3],read=n=>readFileSync(directory+"/"+n,"utf8");
const manifest=JSON.parse(read("prefix101001_seventh_source_manifest.json"));
const raw=readFileSync(directory+"/prefix101001_seventh_certificate.json"),certificate=JSON.parse(raw);
const completed=JSON.parse(read("Prefix101001Seventh_complete_data_review.json"));
if(completed.certificate_sha256!==sha(raw)||completed.invalid_rows!==0)throw Error("review binding");
const files={};for(const f of manifest.files){const b=readFileSync(f.local);if(b.length!==f.bytes||sha(b)!==f.sha256)throw Error("manifest mismatch");files[f.path]={bytes:b.length,sha256:sha(b),git_blob:git(b)};}
const data=read("Prefix101001SeventhData.lean"),defs=new Map(),parsed=new Map();
for(const m of data.matchAll(/^def (leaf\d+|branch\d+|tree) : CodeTree := (.+)$/gm))defs.set(m[1],m[2]);
function parseExpr(text){const ts=text.match(/\.node|\.empty|\d+|leaf\d+|branch\d+|\(|\)/g);let i=0;function p(){if(ts[i]==="("){i++;const n=p();if(ts[i++]!==")")throw Error("close");return n;}if(ts[i]===".empty"){i++;return null;}if(ts[i]===".node"){i++;const key=Number(ts[i++]),rank=Number(ts[i++]);return {key,rank,left:p(),right:p()};}const ref=ts[i++];if(!defs.has(ref))throw Error("reference");return {ref};}const v=p();if(i!==ts.length)throw Error("extra tokens");return v;}
for(const [name,s] of defs)parsed.set(name,parseExpr(s));
const seen=new Set(),leafCounts={},branches={};
function expand(n,lo=-Infinity,hi=Infinity,stack=[]){if(n===null)return [];if(n.ref){if(stack.includes(n.ref))throw Error("recursive tree");seen.add(n.ref);return expand(parsed.get(n.ref),lo,hi,[...stack,n.ref]);}if(!(lo<n.key&&n.key<hi))throw Error("BST ordering");return [...expand(n.left,lo,n.key,stack),{code:n.key,rank:n.rank},...expand(n.right,n.key,hi,stack)];}
const rows=expand(parsed.get("tree"),-Infinity,Infinity,["tree"]);seen.add("tree");
if(seen.size!==defs.size||rows.length!==certificate.rows.length||new Set(rows.map(r=>r.code)).size!==rows.length)throw Error("tree coverage");
for(let i=0;i<rows.length;i++)if(rows[i].code!==certificate.rows[i].code||rows[i].rank!==certificate.rows[i].rank)throw Error("certificate mismatch");
for(const [name,n] of parsed){if(name.startsWith("leaf"))leafCounts[name]=expand(n).length;if(name.startsWith("branch"))branches[name]={code:n.key,rank:n.rank,left:n.left.ref,right:n.right.ref};}
if(Object.keys(leafCounts).length!==128||Object.keys(branches).length!==127||Math.max(...Object.values(leafCounts))>48)throw Error("partition");
const leavesChecked=new Set(),branchesChecked=new Set();
for(let part=0;part<16;part++){const s=read("Prefix101001SeventhRows"+part+".lean");
 for(const m of s.matchAll(/theorem (leaf\d+)_checked : (leaf\d+)\.All \(fun c r => rowOK tree 7 c r=true\) :=\s*allRowsC_sound \(by decide \+kernel\)/g)){if(m[1]!==m[2]||leavesChecked.has(m[1]))throw Error("leaf check");leavesChecked.add(m[1]);}
 for(const m of s.matchAll(/theorem (branch\d+)_checked : rowOK tree 7 (\d+) (\d+)=true := by\s*decide \+kernel/g)){const b=branches[m[1]];if(!b||b.code!==Number(m[2])||b.rank!==Number(m[3])||branchesChecked.has(m[1]))throw Error("branch check");branchesChecked.add(m[1]);}}
if(leavesChecked.size!==128||branchesChecked.size!==127)throw Error("row checks");
function proof(name){if(name.startsWith("leaf"))return name+"_checked";const b=branches[name];return "⟨"+proof(b.left)+","+name+"_checked,"+proof(b.right)+"⟩";}
const main=read("Prefix101001Seventh.lean"),actual=main.match(/theorem rows_checked[\s\S]*?:=\s*([\s\S]*?)\n\ntheorem rows_closed/)[1].replace(/\s/g,"");
if(actual!==proof(parsed.get("tree").ref))throw Error("proof coverage");
const short=read("Prefix101001SeventhShort.lean");
for(let n=0;n<7;n++)if(!short.includes("theorem short"+n+"_checked : (symWords "+n+").all (shortOKC tree)=true")||!short.includes("· exact short"+n+"_checked"))throw Error("short width");
if(!short.includes("apply shortClosed_of_widths")||!short.includes("ShortClosed 7 (R tree)"))throw Error("short consumer");
if(!main.includes("rowsClosed_of_all (by decide) rows_checked")||!main.includes("actual_iterPairs_rank_R (k:=7) (R:=R tree)"))throw Error("semantic consumer");
if(/projectK(?:_congr)?\s+[56]|\(k:=[56]\)|some 8|t≤8/.test(main))throw Error("stale parameter");
if(!main.includes("projectK_congr 7")||!main.includes("t≤27")||!main.includes("no_palindrome_through_100 (t+1) (by omega) hpal"))throw Error("time bridge");

const exactTarget="def target (c : Fin 3) : List Nat := if c.val=0 then [11,0,11,0,0,0,11] else if c.val=1 then [11,0,11,0,0,11,0] else [11,0,11,0,0,11,11]";
if(!data.replace(/\s+/g," ").includes(exactTarget))throw Error("target definition");
if((main.match(/projectK_congr 7/g)||[]).length!==2)throw Error("canonical congruence count");

const clean=manifest.files.map(f=>readFileSync(f.local,"utf8")).join("\n").replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
if(/\b(sorry|admit|axiom|unsafe)\b/.test(clean))throw Error("unsupported declaration");
const report={nonblocking_doc_notes:["The two main docstrings still say either target and Neither target; the actual signatures, Fin3 selector and proof correctly cover three targets."],schema:"direct196-seventh-emitted-source-review-v1",status:"SEMANTIC_SOURCE_REVIEW_PASS; compilation and official replay pending",certificate_sha256:sha(raw),completed_data_review_sha256:sha(readFileSync(directory+"/Prefix101001Seventh_complete_data_review.json")),source_manifest_sha256:sha(readFileSync(directory+"/prefix101001_seventh_source_manifest.json")),files,tree_rows:rows.length,leaf_count:128,leaf_min_rows:Math.min(...Object.values(leafCounts)),leaf_max_rows:Math.max(...Object.values(leafCounts)),branch_checks:127,leaf_checks:128,short_widths_checked:[0,1,2,3,4,5,6],short_input_count:10467,tree_matches_certificate:true,assembled_rows_proof_matches_tree:true,stale_prior_width_parameters:0,target_ranks:certificate.target_ranks,semantic_findings:["Every CodeTree key/rank matches the separately audited finite certificate; all5536 rows occur exactly once in the strict BST.","All leaf checks use the SAME complete tree in rowOK. All127 branch rows are checked. The nested rows_checked proof follows the exact tree and covers every leaf/branch.","Existing CodeCert.rowsClosed_of_all supplies complete long inverse closure at k7<=32; shortClosed_of_widths covers exact short widths0..6.","actual_iterPairs_rank_R receives RowsClosed7 and ShortClosed7 for the same CodeCert.R tree.","Canonical ordinary transport consistently uses projectK7/projectK_congr7 and canonical_unique, retaining short widths and actual orbit time.","The actual196 consumer derives t<=27, hence t+1<=28<=100, and invokes the established finite100 exclusion.","No sharpness claim, new axiom, admitted proof, source modification, compiler invocation, or ref mutation."],endpoints:["Direct196Overflow.Prefix101001Seventh.certificate_checked","Direct196Overflow.Prefix101001Seventh.iterated_prefix_ancestry","Direct196Overflow.Prefix101001Seventh.ordinary_prefix_ancestry","Direct196Overflow.Prefix101001Seventh.no_196_palindrome_after_prefix"]};
writeFileSync(output,JSON.stringify(report,null,2)+"\n");process.stdout.write(JSON.stringify(report,null,2)+"\n");

