#!/usr/bin/env node
'use strict';
// Independent read-only review of the actual migration, not a search or formal proof.
const fs=require('fs'),path=require('path'),crypto=require('crypto');
const [oldFile,producerRoot,outFile,sourceCommit]=process.argv.slice(2);
if(!oldFile||!producerRoot||!outFile)throw Error('usage: audit-paired-migration.js old-frontier.json producer-root output.json');
const p=path.join(producerRoot,'research/checkpoints/4363-w20-t240');
const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
const gitblob=b=>crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex');
const oldBytes=fs.readFileSync(oldFile),newBytes=fs.readFileSync(path.join(p,'paired-frontier.json'));
if(hash(oldBytes)!=='47cded9c2afcc042438ee60de12f909562c9c59efe8ade25675671ff04ded51d')throw Error('Wrong original cursor');
const old=JSON.parse(oldBytes),neu=JSON.parse(newBytes);
function unpack(d){let prior=d.rootDomains;return d.frames.map((f,k)=>{let a=prior.slice();for(const [v,m]of f.delta){if(!Number.isInteger(v)||v<0||v>=a.length||!m||(m&a[v])!==m)throw Error('bad delta '+k);a[v]=m;}prior=a;return{...f,domains:a};});}
const O=unpack(old),N=unpack(neu),assert=(b,m)=>{if(!b)throw Error(m);};
assert(O.length===N.length,'frame count changed');
const fields=['nodes','failures','constraintEvents','rowEvents','slices','elapsedMs','predicate_commit','tail_source','original_csp_git_blob'];
for(const k of fields)assert(JSON.stringify(old[k])===JSON.stringify(neu[k]),'changed '+k);
const pc=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
function sub(a,b){assert(a.length===b.length,'length mismatch');let masks=0,values=0;for(let i=0;i<a.length;i++){assert(b[i]&&(a[i]&b[i])===b[i],'not stronger '+i);if(a[i]!==b[i]){masks++;values+=pc(a[i])-pc(b[i]);}}return{changed_variables:masks,removed_values:values};}
const frameChecks=[];
for(let i=0;i<O.length;i++){
 for(const k of ['v','values','next'])assert(JSON.stringify(O[i][k])===JSON.stringify(N[i][k]),'branch changed '+i+' '+k);
 if(i)assert(N[i].domains[N[i-1].v]===1<<N[i-1].values[N[i-1].next-1],'parent mismatch '+i);
 const mask=N[i].values.reduce((m,x)=>m|1<<x,0);
 assert((N[i].domains[N[i].v]&mask)===N[i].domains[N[i].v],'missing alternatives');
 frameChecks.push({frame:i,variable:N[i].v,next:N[i].next,value_order_preserved:true,...sub(O[i].domains,N[i].domains)});
}
const paired=require(path.join(p,'paired-search.js')),{capCSP}=require(path.join(p,'csp.js'));
const fixtureBytes=fs.readFileSync(path.join(producerRoot,'calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json'));
assert(gitblob(fixtureBytes)==='08c39e2bc0f395a58018ff723c5a127df241d689','Changed original fixture');
const fixture=JSON.parse(fixtureBytes),base=capCSP(23,fixture),cur=paired.build();
assert(cur.constraints.length===base.constraints.length+240,'constraint count');
for(let i=0;i<base.constraints.length;i++)assert(JSON.stringify(base.constraints[i])===JSON.stringify(cur.constraints[i]),'changed original constraint '+i);
for(const k of ['domains','names','X','U','V','C','H','cuts','masks','left','right'])assert(JSON.stringify(base[k])===JSON.stringify(cur[k]),'changed original data '+k);
const dom=JSON.parse(fs.readFileSync(path.join(p,'paired-domains.json')));
for(let t=0;t<240;t++){
 const c=cur.constraints[base.constraints.length+t];
 assert(JSON.stringify(c.vars)===JSON.stringify([base.X[t][20],base.X[t][21]]),'pair vars '+t);
 assert(JSON.stringify(c.table)===JSON.stringify(dom[t%12].map(q=>[q%19,Math.floor(q/19)])),'pair table '+t);
 for(const v of c.vars)assert(cur.inc[v].includes(base.constraints.length+t),'pair incidence');
}
for(let v=0;v<base.inc.length;v++)assert(base.inc[v].every((n,i)=>cur.inc[v][i]===n),'changed original incidence '+v);
const pins={};
for(const name of ['paired-search.js','paired-domains.json','csp.js','row-support.js','paired-frontier.json']){
 const b=fs.readFileSync(path.join(p,name));pins[name]={sha256:hash(b),git_blob:gitblob(b),bytes:b.length};
}
const receipt={status:'PASS_INDEPENDENT_SOURCE_AND_CURSOR_REVIEW',source_commit:sourceCommit||null,source_base_commit:'df95d6dd0240bc020bf46dbf48c65e818fb34e79',original_cursor_commit:'126d1af27b0a0df49976840e290d69d65f539442',original_cursor_sha256:hash(oldBytes),review_script_sha256:hash(fs.readFileSync(__filename)),source_pins:pins,fixture_git_blob:gitblob(fixtureBytes),nodes:old.nodes,failures:old.failures,frames:O.length,variables:old.rootDomains.length,unchanged_metadata:fields,root:sub(old.rootDomains,neu.rootDomains),frame_checks:frameChecks,all_parent_decisions_retained:true,original_constraints:base.constraints.length,total_constraints:cur.constraints.length,actual_pair_coordinate_indices:[20,21],all_original_constraint_records_and_arrays_preserved:true,all_original_incidence_prefixes_preserved:true,pair_code:'19 * penultimate + third',no_propagation_or_search:true,lean_basis:{commit:'e19e8d9ca063995ae0c825d13ebc068b53118975',theorem:'W20ScalarT240.caps_third_domains',table_git_blob:'8d7fd849fbef674c289e191e1e8a1569c1063034',run:51531231067},scope:'Implementation and exact-byte/frame review, not a Lean proof of the JavaScript engine, SAT result, cap witness or P196 verdict.'};
fs.writeFileSync(outFile,JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify({status:receipt.status,frames:receipt.frames,nodes:receipt.nodes,root:receipt.root,source_sha256:pins['paired-search.js'].sha256,cursor_sha256:pins['paired-frontier.json'].sha256,receipt:outFile}));
