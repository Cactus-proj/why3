#@ use mach.asm.X86

.text
.global f

f:
        mov     $1, %rax
.loop:
#@ invariant true
        jne     .impair
        jle     .return
.pair:
        mov     $1, %rax
        jmp     .loop
.impair:
        mov     $1, %rax
        jmp     .loop
.return:
        ret

