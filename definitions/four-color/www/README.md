# Four-color challenge website

Open `index.html` in a browser. The static HTML and CSS work directly from
this directory. Use the browser’s Find command to search the reference.
`definition-jump.js` keeps visible definitions in place and restarts the
CSS highlight when a symbol is selected again.

To regenerate the page from the repository root, build a fresh one-universe
challenge and pass it to the generator.

```sh
make build-axioms print-dump definitions/four-color/build-challenge
mkdir -p build/four-color
./build-axioms --universes 1 build/four-color/www-base.umd
./definitions/four-color/build-challenge four-color \
  build/four-color/www-base.umd build/four-color/www-challenge.umd
python3 definitions/four-color/www/build.py build/four-color/www-challenge.umd
```

The generator audits the challenge and copies it byte for byte to
`challenge.umd`. `challenge.txt` is the verbatim `print-dump --math` output.
`index.html` renders the definitions, declarations and axioms using
`template.html` and `style.css`. Use `build.py --check CHALLENGE.umd` to
check all three generated files.

Edit `config.json` for descriptions, featured definitions, source links and
annotations. A layout item inserts a line break before a unique fragment
of the printed formula. Set `indent` for alignment and `note` for a comment.
The generator requires those fragments to match so annotations cannot
silently move when the formal statement changes.
