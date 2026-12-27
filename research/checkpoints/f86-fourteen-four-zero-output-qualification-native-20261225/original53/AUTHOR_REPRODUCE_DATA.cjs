// Pure DATA reproduction only. Never import the project/controller/runtime code.
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const root = path.resolve(process.argv[2] || __dirname);
const recipe = JSON.parse(fs.readFileSync(path.join(root, 'AUTHOR_DATA_INPUT_RECIPE.json'), 'utf8'));
const files = Object.fromEntries(recipe.paths.map(n => {
  if (n.includes('TRANSFER_PRIVATE') || path.isAbsolute(n) || n.split('/').includes('..')) throw Error('Unsafe DATA path');
  return [n, fs.readFileSync(path.join(root,n),'utf8')];
}));
const context = vm.createContext({});
vm.runInContext(files['AUTHOR_HASH_HELPERS.js'], context);
vm.runInContext(files['AUTHOR_DATA_CHECKER.js'], context);
context.files = files;
const report = vm.runInContext('verifyFifteenth53Gate(files,{fingerprint,canon})', context);
const text = JSON.stringify(report,null,2)+'\n';
if(process.argv[3]) fs.writeFileSync(process.argv[3],text); else process.stdout.write(text);
if(report.failed.length) process.exitCode = 1;
