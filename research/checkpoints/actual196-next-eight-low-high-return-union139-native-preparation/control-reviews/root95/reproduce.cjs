"use strict";
const fs=require("fs"),path=require("path"),cp=require("child_process");
const {H}=require("./hash_runtime.cjs"),check=require("./check_control.cjs");
const refs=JSON.parse(fs.readFileSync(path.join(__dirname,"REFERENCES.json"),"utf8")).references;
const repo=path.resolve(process.argv[2]||process.cwd()),files={};
for(const r of refs){
 const body=cp.execFileSync("git",["-C",repo,"show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:32*1024*1024});
 const actual=H(body);
 for(const k of ["bytes","sha256","git_blob"])if(actual[k]!==r[k])throw Error("Reference mismatch "+r.id+" "+k);
 files[r.id]=body;
}
const git=JSON.parse(fs.readFileSync(path.join(__dirname,"ACTUAL_GIT_AUTHORITY.json"),"utf8"));
const actual=check({references:refs,files,git});
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"CURRENT_CHECKS.json"),"utf8"));
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("Returned current checker result differs");
process.stdout.write(JSON.stringify({status:"PASS",checks_passed:actual.checks_passed,checks_failed:actual.checks_failed,whole_references:refs.length})+"\n");
if(actual.checks_failed)process.exitCode=1;
