# Design System: Verify-Guard Evidence Workbench

## 1. Visual Theme and Atmosphere
Verify-Guard ships a zero-upload local verification workbench built strictly in **Operate** mode. Reviewers open the report during pull request triage to answer three concrete questions within seconds: whether the merge is safe, which deterministic or formal rule fired, and what exact AST, Z3 SMT, or runtime evidence proves the finding.

The visual surface prioritizes scanability, structural predictability, and high-contrast legibility under studio and office lighting:
- **Canvas and Planes:** A cool mist-slate canvas (`#F4F6F9`) frames crisp white inspection panels (`#FFFFFF`) and subtle slate toolbars (`#F8FAFC`).
- **Single Elevation Rule:** Hierarchy relies exclusively on `1px solid #DFE3EC` structural hairlines and `1px solid #E8ECF2` internal row dividers. Panels never combine borders with diffuse drop shadows, never nest card boxes inside cards, and never apply thick colored side borders.
- **Density:** `7 / 10` (High-density engineering triage with `tabular-nums` alignment across every line number, digest, timing, and rule count).
- **Variance:** `6 / 10` (Asymmetric `5fr 7fr` overview and policy splits paired with `1fr 1fr` side-by-side Base-versus-Head code comparison; zero three-column equal marketing cards).
- **Motion:** `3 / 10` (Fast `150ms cubic-bezier(0.22, 1, 0.36, 1)` state feedback on hover and focus; zero page-load choreography, zero pulsing decorative dots, and complete stillness under `prefers-reduced-motion: reduce`).

## 2. Color Palette and Roles
Every color in the workbench is declared below. Signal Vermilion stays under 80% HSL saturation and is reserved strictly for blocking emphasis, active tab selection, keyboard focus rings, and the primary deterministic waiver export action:

- **Mist Slate Canvas** (`#F4F6F9`): Root page background and inactive tab underline baseline.
- **Pure Inspection Surface** (`#FFFFFF`): Primary panel background, table body surface, input background, and sticky human approval bar surface.
- **Toolbar and Gutter Slate** (`#F8FAFC`): Sticky filter bar surface, table column headers, and code line-number gutters.
- **Structural Hairline** (`#DFE3EC`): Outer `1px` panel border and major structural section boundary.
- **Internal Row Divider** (`#E8ECF2`): `1px` horizontal divider separating table rows, findings, and code metadata blocks inside a panel.
- **Primary Ink** (`#14171F`): Headings, verdict figures, active tab labels, and primary code text (`17.92:1` contrast on `#FFFFFF`; pure `#000000` is prohibited).
- **Body Ink** (`#454C59`): Finding explanations, remediation guidance, and table cell text (`8.64:1` contrast on `#FFFFFF`, `7.98:1` on `#F4F6F9`).
- **Metadata and Control Border Ink** (`#5E6675`): Timestamps, SHA-256 digests, form labels, and `1px` interactive form control borders (`5.78:1` contrast on `#FFFFFF`, `5.34:1` on `#F4F6F9`, satisfying both WCAG AA text and WCAG 1.4.11 non-text control boundary contrast).
- **Signal Vermilion** (`#C92A1D`, HSL `5deg, 75%, 45%`): Primary accent for `2px` active tab underline, `2px` sticky approval bar top rule, `:focus-visible` outline, text caret, and primary export button fill (`5.48:1` contrast with `#FFFFFF`).
- **Signal Vermilion Hover** (`#AD2217`): Active hover and pressed fill for the primary export button (`6.96:1` contrast with `#FFFFFF`).
- **Vermilion Tint Surface** (`#FDF1F0` with `#F4CECB` border and `#A61E13` ink): `BLOCK` severity badges (`6.75:1` contrast), diff deletion line tint, and `::selection` highlight.
- **Verified Forest** (`#EAF7F0` surface with `#CBEBD9` border and `#136C43` ink): `PASS` verdict badges, verified receipt indicators, and diff addition line tint (`5.86:1` contrast).
- **Caution Ochre** (`#FEF5E6` surface with `#F7DFB5` border and `#8F5300` ink): `WARN` severity badges and degraded-mode notices (`5.00:1` contrast).
- **Info and Disabled Slate** (`#EEF2F6` surface with `#D5DCE6` border and `#334155` badge ink / `#5E6675` disabled ink): `INFO` and `WAIVED` badges (`9.20:1` contrast) plus disabled button and non-waivable checkbox states.

## 3. Typography Rules
- **Sans UI Font Stack:** `'Rubik', 'PingFang SC', system-ui, -apple-system, sans-serif`
- **Monospace Data and Code Font Stack:** `'JetBrains Mono', 'SFMono-Regular', Menlo, Consolas, monospace` with `font-variant-numeric: tabular-nums` enforced on all counts, line numbers, digests, Z3 solver timings, and source code diffs.
- **Fixed Operate Type Ramp (16px root, zero fluid `clamp()`, zero values below `12px`):**
  - **Verdict Display Figure:** `1.5rem` (`24px`), `font-weight: 700`, `line-height: 1.25`, `letter-spacing: -0.02em` (`1.6x` dominant hierarchy step over `15px` body copy).
  - **Workbench Title (`h1`):** `1.375rem` (`22px`), `font-weight: 700`, `line-height: 1.35`, `letter-spacing: -0.02em`, `text-wrap: balance` (`1.29x` adjacent step over `17px` `h2`).
  - **Panel Section Heading (`h2`):** `1.0625rem` (`17px`), `font-weight: 700`, `line-height: 1.4`, `letter-spacing: -0.01em`, `text-wrap: balance`.
  - **Finding and Sub-Section Heading (`h3`):** `0.9375rem` (`15px`), `font-weight: 600`, `line-height: 1.45`, `text-wrap: balance`.
  - **Body Copy and Form Controls:** `0.9375rem` (`15px`), `font-weight: 400`, `line-height: 1.6`, `text-wrap: pretty`, prose measure capped at `65ch`.
  - **Code Blocks, Table Cells, and Field Labels:** `0.875rem` (`14px`), `line-height: 1.55`.
  - **Semantic Badges and Table Column Headers:** `0.75rem` (`12px`), `font-weight: 600`, `line-height: 1.35`.
- **Prohibited Type Choices:** Never load `Inter`, `Roboto`, `Fraunces`, `Geist`, `Plus Jakarta Sans`, `Space Grotesk`, or any serif typeface. Never place uppercase kicker or eyebrow labels above headings. Never skip heading levels (`h1` to `h2` to `h3` strictly sequential).

## 4. Border Radius and Elevation System
Only four radius tokens exist across the workbench:
- **Panel Radius:** `10px` (`.vg-panel` top-level inspection containers).
- **Control and Code Radius:** `6px` (search input, select dropdowns, buttons, and standalone code surfaces).
- **Badge Radius:** `4px` (inline semantic status chips).
- **Flush Bar Radius:** `0px` (top header, filter bar, bottom-bordered tab triggers, and sticky bottom approval bar).

## 5. Component Stylings and Accessibility
- **Zero-Upload Content Security Policy:** The document head embeds `<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; img-src data:; base-uri 'none'; form-action 'none'">`. Filter controls use `<div role="search">` rather than `<form>`, and embedded JSON escapes `<`, `>`, `&`, `U+2028`, and `U+2029`.
- **Unified Inline SVG Iconography:** Zero Unicode emoji or dingbat glyphs appear anywhere. Every icon is an inline `24x24` SVG rendered with `stroke-width="1.75"`, `stroke-linecap="round"`, `stroke-linejoin="round"`, `aria-hidden="true"`, and `focusable="false"`.
- **Command and Filter Toolbar:** Every input and `<select>` binds to an explicit visible `<label for="...">` and enforces `min-height: 44px` with at least `8px` gap between adjacent interactive targets.
- **Distilled 4-Tab ARIA Architecture:** A single `role="tablist"` exposes four `role="tab"` triggers (`Overview and Gate Matrix`, `AST and Diff Evidence`, `Z3 Proofs and Runtime Penetration`, `Audit Trail and Baseline Waivers`) using roving `tabindex` (`0` active, `-1` inactive) and full `ArrowLeft`, `ArrowRight`, `Home`, and `End` keyboard navigation.
- **Sticky Deterministic Human Approval Bar:** Anchored at the bottom of the viewport with `border-top: 2px solid #C92A1D` on `#FFFFFF`. Non-waivable rules (`VG008`, `VG009`, `VG012`) render disabled checkboxes with an explicit security lock explanation. Selecting waivable findings and providing a Reviewer ID plus Engineering Reason enables local `Blob` download of an unsigned draft `.verify-guard.waivers.json` pinned to `(base_ast_sha256, head_ast_sha256)`, paired with the exact maintainer `verify-guard waive --sign-key-file` Ed25519 signing CLI command.
- **Themed Browser Surfaces:** Custom `::selection` (`#FDF1F0` / `#A61E13`), `caret-color: #C92A1D`, `:focus-visible` (`2px solid #C92A1D`, `outline-offset: 2px`), `scroll-padding-top: 88px`, and `scroll-padding-bottom: 116px` keep focused elements unobstructed by sticky bars.

## 6. Layout Principles
- **Container Discipline:** Content centers within `max-width: 1360px` with symmetrical horizontal padding (`24px` desktop, `16px` below `900px`) and `overflow-x: clip` on the page shell.
- **Asymmetric Overview (`5fr 7fr`):** Tab 1 pairs the `5fr` Gate Verdict, provenance summary, and active findings column on the left with the `7fr` complete `VG001` to `VG012` 12-rule verification matrix on the right.
- **Side-by-Side Diff Inspector (`1fr 1fr`):** Tab 2 aligns `Base (merge_base)` and `Head` code snippets and canonical AST SHA-256 digests in equal-width columns with explicit `-` and `+` line markers.
- **Responsive Collapse (`<= 900px`):** Multi-column grids collapse cleanly to `1fr`, sticky toolbars revert to static flow so small viewports remain unobstructed, and wide data tables scroll within focusable horizontal wrappers (`overflow-x: auto`).

## 7. Explicit Anti-Patterns (Banned)
- Zero emojis or decorative Unicode symbols anywhere in UI labels, tables, badges, or source comments.
- Zero purple, violet, neon cyan, or warm cream AI palettes, zero gradient text, and zero `backdrop-filter` glass blur.
- Zero `>1px` colored `border-left` or `border-right` side-tab accents on cards or rows.
- Zero nested cards (never place a bordered card box inside another `.vg-panel`).
- Zero eyebrow or kicker labels above `h1`, `h2`, or `h3` headings.
- Zero external network requests, CDN fonts, analytics beacons, or unapproved automatic file mutations.
