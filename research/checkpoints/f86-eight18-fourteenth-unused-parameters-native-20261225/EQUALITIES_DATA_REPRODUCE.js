#!/usr/bin/env node
'use strict';
const fs=require('fs'),path=require('path');
const root=process.argv[2],dest=process.argv[3];
if(!root||!dest)throw Error('usage: node EQUALITIES_DATA_REPRODUCE.js PACKET REPORT');
const read=n=>fs.readFileSync(path.join(root,n),'utf8');
const recipe=JSON.parse(read('EQUALITIES_DATA_INPUT_RECIPE.json'));
const files=Object.fromEntries(recipe.ordered_text_paths.map(n=>[n,read(n)]));
const H=new Function(files['EQUALITIES_HASH_HELPERS.js']+'; return {utf8,sha1bytes,sha256bytes,fingerprint,hashEntries,buildGitTree,canon};')();
const map=JSON.parse(files['BODY_BINDINGS.json']);
const rows=map.files.concat(map.exclusions.map(n=>({path:n,...H.fingerprint(files[n])}))).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
const check=new Function(files['EQUALITIES_AUTHOR_DATA_CHECKER.js']+'; return verifyFourteenthEqualities51Gate;')();
const report=check({files,rows},H);
const output=JSON.stringify(report,null,2)+'\n';fs.writeFileSync(dest,output);
if(output!==files['EQUALITIES_AUTHOR_DATA_CHECKS.json'])throw Error('complete report differs');
if(report.failed.length)throw Error('author DATA failure');
process.stdout.write(JSON.stringify({status:report.status,check_count:report.check_count,exact_report:true})+'\n');
