import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
const root = path.dirname(fileURLToPath(import.meta.url));
const files = {};
function walk(dir, prefix = '') {
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    const name = prefix + e.name;
    if (e.isDirectory()) walk(path.join(dir, e.name), name + '/');
    else files[name] = fs.readFileSync(path.join(dir, e.name), 'utf8');
  }
}
walk(root);
const reproduce = new Function(files['reproduce_review.js'] + '\nreturn reproduceFiveTwoSixReview;')();
const result = reproduce(files);
const text = JSON.stringify(result, null, 2) + '\n';
if (text !== files['REPRODUCTION.json']) throw new Error('Saved reproduction result mismatch');
process.stdout.write(text);
