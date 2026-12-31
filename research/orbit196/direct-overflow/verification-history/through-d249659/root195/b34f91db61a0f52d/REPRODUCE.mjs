import fs from 'node:fs';
const [inputsPath, checkerPath] = process.argv.slice(2);
if (!inputsPath || !checkerPath) throw new Error('Usage: node REPRODUCE.mjs COMPLETE_INPUTS.json CHECKER.js');
const input = JSON.parse(fs.readFileSync(inputsPath, 'utf8'));
const checker = new Function('return ' + fs.readFileSync(checkerPath, 'utf8'))();
const result = checker(input);
process.stdout.write(JSON.stringify(result, null, 2) + '\n');
process.exitCode = result.failed === 0 ? 0 : 1;
